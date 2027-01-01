//! Linux range-fold experiment, sections 333–336 of performance.ja.md.
//! Use the release contend example beside this executable. GNU timeout
//! bounds each isolated child. Plotting needs only the archived numeric CSV.

#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]
use std::fmt::Write as _;
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    path::Path,
    process::Command,
};
const WIDTHS: [usize; 3] = [4, 4096, 65536];
const PERM: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];
const UPDATES: u64 = 256;
const WORKERS: u64 = 4;
const HEADER: &str = "round,width,method,wall_ns,retries,p50_ns,p99_ns,max_ns,groups";
const STATS: &str = ",scans,incremental,switches";
#[derive(Clone, Copy, PartialEq)]
enum Trial {
    Fold,
    Gather,
    Summary,
    Plan,
}
impl Trial {
    fn methods(self) -> &'static [&'static str] {
        match self {
            Self::Fold => &["vec", "direct", "ahead"],
            Self::Gather => &["during", "drain", "before"],
            Self::Summary => &["before", "summary"],
            Self::Plan => &["scan", "delta", "auto"],
        }
    }
    fn rounds(self) -> usize {
        match self {
            Self::Summary => 8,
            Self::Plan => 12,
            _ => 6,
        }
    }
    fn header(self) -> String {
        format!("{HEADER}{}", if self == Self::Plan { STATS } else { "" })
    }
    fn schedule(self) -> Vec<(usize, usize, &'static str)> {
        let mut jobs = vec![];
        for r in 0..self.rounds() {
            let mut widths = WIDTHS;
            if r % 2 == 0 {
                widths.reverse();
            }
            let order = if self == Self::Summary {
                [r % 2, 1 - r % 2, 2]
            } else {
                PERM[r % 6]
            };
            for w in widths {
                for i in order {
                    if let Some(&method) = self.methods().get(i) {
                        jobs.push((r + 1, w, method));
                    }
                }
            }
        }
        jobs
    }
}

fn numbers(s: &str) -> Vec<u64> {
    s.trim()
        .split(',')
        .map(|n| n.parse().expect("non-numeric benchmark field"))
        .collect()
}
fn validate(method: &str, fields: &[u64], plan: bool) {
    assert_eq!(fields.len(), if plan { 9 } else { 6 });
    let groups = fields[5];
    assert!(fields[0] > 0 && (UPDATES / WORKERS..=UPDATES).contains(&groups));
    if plan {
        let scans = fields[6];
        assert!((groups..=UPDATES).contains(&scans) && fields[7] <= groups);
        match method {
            "scan" => assert_eq!(scans, UPDATES),
            "delta" => assert_eq!(scans, groups),
            _ => {}
        }
    }
}

fn measure(trial: Trial, path: &Path) -> io::Result<()> {
    let binary = env::current_exe()?.with_file_name("contend");
    // SAFETY: sysconf takes a system selector without any pointer arguments.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    assert!(page > 0);
    let mut out = File::create_new(path)?;
    writeln!(out, "{}", trial.header())?;
    for (round, width, method) in trial.schedule() {
        let tmp = tempfile::tempdir()?;
        let mut cmd = Command::new("timeout");
        cmd.arg("180s")
            .arg(&binary)
            .arg("ordered-range")
            .arg(tmp.path())
            .arg("shared")
            .arg(WORKERS.to_string());
        for (key, _) in env::vars_os() {
            if key.as_encoded_bytes().starts_with(b"PC_") {
                cmd.env_remove(key);
            }
        }
        cmd.env("PC_PIN", "1")
            .env("PC_HISTORY_LIMIT", page.to_string())
            .env("PC_FOLD_WIDTH", width.to_string())
            .env("PC_CERTIFY_US", if method == "drain" { "0" } else { "180" });
        if trial == Trial::Plan {
            cmd.env("PC_PLAN", if method == "auto" { "16" } else { method });
        }
        if method == "summary" {
            cmd.env("PC_SUMMARY", "1");
        }
        if trial == Trial::Plan || matches!(method, "before" | "summary" | "drain") {
            cmd.env("PC_GATHER_FIRST", "1");
        }
        if method != "vec" {
            cmd.env(
                "PC_FOLD_AHEAD",
                if method == "direct" { 0 } else { 16 * 1024 }.to_string(),
            );
        }
        let output = cmd.output()?;
        let err = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            return Err(io::Error::other(format!(
                "{round}/{width}/{method} {} {err}",
                output.status
            )));
        }
        let mut fields = numbers(&String::from_utf8_lossy(&output.stdout));
        assert_eq!(fields.len(), 5);
        let mut stats = numbers(&err);
        fields.push(stats.pop().unwrap());
        fields.extend(stats);
        validate(method, &fields, trial == Trial::Plan);
        write!(out, "{round},{width},{method}")?;
        for v in fields {
            write!(out, ",{v}")?;
        }
        writeln!(out)?;
    }
    Ok(())
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    f64::midpoint(v[(v.len() - 1) / 2], v[v.len() / 2])
}

fn chart(trial: Trial, csv: &str) -> String {
    let mut lines = csv.lines();
    assert_eq!(lines.next().unwrap(), trial.header());
    let mut rows = vec![];
    for (r, w, m) in trial.schedule() {
        let line = lines.next().expect("missing trial");
        let fields = numbers(
            line.strip_prefix(&format!("{r},{w},{m},"))
                .expect("unexpected trial order"),
        );
        validate(m, &fields, trial == Trial::Plan);
        rows.push((w, m, fields));
    }
    assert!(lines.next().is_none());
    let mut data = vec![];
    for (width, label) in WIDTHS.into_iter().zip(["4", "4,096", "65,536"]) {
        let mut base = vec![];
        for &method in trial.methods() {
            let g: Vec<_> = rows
                .iter()
                .filter(|(w, m, _)| *w == width && *m == method)
                .map(|row| &row.2)
                .collect();
            let col = |i: usize| median(g.iter().map(|f| f[i] as f64).collect());
            let rates: Vec<_> = g
                .iter()
                .map(|f| UPDATES as f64 * 1e9 / f[0] as f64)
                .collect();
            if base.is_empty() {
                base.clone_from(&rates);
            }
            let ratio = median(rates.iter().zip(&base).map(|(x, y)| x / y).collect());
            let min = rates.iter().copied().fold(f64::INFINITY, f64::min);
            let max = rates.iter().copied().fold(0., f64::max);
            let rate = median(rates);
            let groups = col(5);
            print!(
                "|{label}|{method}|{rate:.0} ({min:.0}–{max:.0})|{ratio:.2}×|{:.2}|{groups}|",
                col(3) / 1e6
            );
            let count = match trial {
                Trial::Plan => {
                    print!("{}|{}|{}|", col(6), col(7), col(8));
                    col(6)
                }
                Trial::Summary => {
                    let scans = if method == "summary" {
                        groups
                    } else {
                        UPDATES as f64
                    };
                    print!("{scans}|");
                    scans
                }
                _ => groups,
            };
            println!();
            data.push((format!("{label} / {method}"), [rate, count]));
        }
    }
    let height = if trial == Trial::Summary { 370 } else { 510 };
    let times = match trial {
        Trial::Summary => "eight",
        Trial::Plan => "twelve",
        _ => "six",
    };
    let right = if matches!(trial, Trial::Plan | Trial::Summary) {
        "Full scans"
    } else {
        "Publications"
    };
    let mut svg = format!(
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="840" height="{height}">
<rect width="100%" height="100%" fill="white"/>
<g font-family="sans-serif" font-size="15" fill="#143553">
<text x="20" y="25">Ordered updates · four writers · median of {times} runs</text>
<text x="202" y="55">Updates/s ↑</text><text x="540" y="55">{right} per 256 updates</text>
"##
    );
    for (i, (label, vals)) in data.iter().enumerate() {
        let y = 76 + i * 46 + i / trial.methods().len() * 8;
        writeln!(svg, "<text x=\"20\" y=\"{}\">{label}</text>", y + 17).expect("write to a string");
        for (j, (x, color)) in [(202.0, "#167569"), (540.0, "#995321")]
            .into_iter()
            .enumerate()
        {
            let v = vals[j];
            let width = 224. * v / data.iter().map(|d| d.1[j]).fold(0., f64::max);
            writeln!(
                svg,
                r#"<rect x="{x}" y="{y}" width="{width:?}" height="22" fill="{color}"/><text x="{:?}" y="{}">{v:.1}</text>"#,
                x + width + 6.,
                y + 17
            )
            .expect("write to a string");
        }
    }
    svg + "</g></svg>\n"
}
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage =
        || io::Error::other("range_fold (measure|plot) (fold|gather|summary|plan) CSV [NEW_SVG]");
    let [action, mode, csv, rest @ ..] = args.as_slice() else {
        return Err(usage());
    };
    let trial = match mode.as_str() {
        "fold" => Trial::Fold,
        "gather" => Trial::Gather,
        "summary" => Trial::Summary,
        "plan" => Trial::Plan,
        _ => return Err(usage()),
    };
    match (action.as_str(), rest) {
        ("measure", []) => measure(trial, Path::new(csv)),
        ("plot", [svg]) => {
            let result = chart(trial, &fs::read_to_string(csv)?);
            File::create_new(svg)?.write_all(result.as_bytes())
        }
        _ => Err(usage()),
    }
}

#[test]
fn archived_charts_are_reproducible() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("measurements");
    for (trial, section) in [
        (Trial::Fold, 333),
        (Trial::Gather, 334),
        (Trial::Summary, 335),
        (Trial::Plan, 336),
    ] {
        let path = dir.join(format!("fold{section}"));
        let csv = fs::read_to_string(path.with_extension("csv")).unwrap();
        let svg = fs::read_to_string(path.with_extension("svg")).unwrap();
        assert_eq!(chart(trial, &csv), svg);
    }
}
