//! Command line for the measurement programs: `lab chart <name>` rebuilds a
//! chart from CSV, `lab run <name>` drives an experiment and `lab summary
//! <name>` turns CSV on standard input into a Markdown report. Run it from
//! `tools/bench`; default paths are relative to that directory.
use persist_bench::{charts, experiments, summaries, table::Table};
use std::{
    env, fs,
    io::{self, Read},
    process::ExitCode,
};

const USAGE: &str = "usage: lab chart <name> [input.csv ...] [output.svg]\n       lab run <name> <arguments>\n       lab summary <name> [arguments] < input.csv\n       lab charts | lab runs | lab summaries";

fn chart(name: &str, paths: &[String]) -> Result<(), String> {
    let entry =
        charts::find(name).ok_or_else(|| format!("no chart named {name:?}; see `lab charts`"))?;
    // Explicit paths replace the archived ones: all inputs, then the output.
    let (inputs, output): (Vec<&str>, &str) = match paths.len() {
        0 => (entry.inputs.to_vec(), entry.output),
        n if n == entry.inputs.len() + 1 => (
            paths[..n - 1].iter().map(String::as_str).collect(),
            &paths[n - 1],
        ),
        n => {
            return Err(format!(
                "{name} takes {} input(s) and an output, got {n} path(s)",
                entry.inputs.len()
            ));
        }
    };
    let tables = inputs
        .iter()
        .map(|path| Table::read(path).map_err(|e| format!("{path}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    let chart = (entry.build)(&tables)?;
    print!("{}", chart.notes);
    fs::write(output, chart.svg).map_err(|e| format!("{output}: {e}"))
}

fn summary(name: &str, arguments: &[String]) -> Result<(), String> {
    let entry = summaries::find(name)
        .ok_or_else(|| format!("no summary named {name:?}; see `lab summaries`"))?;
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|e| format!("standard input: {e}"))?;
    print!("{}", (entry.run)(&input, arguments)?);
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let result = match words.as_slice() {
        ["charts"] => {
            for entry in charts::ALL {
                println!(
                    "{}\t{}\t{}",
                    entry.name,
                    entry.inputs.join(" "),
                    entry.output
                );
            }
            Ok(())
        }
        ["runs"] => {
            for entry in experiments::ALL {
                println!("{} {}", entry.name, entry.usage);
            }
            Ok(())
        }
        ["summaries"] => {
            for entry in summaries::ALL {
                println!("{} {}", entry.name, entry.usage);
            }
            Ok(())
        }
        ["summary", name, ..] => summary(name, &args[2..]),
        ["chart", name, ..] => chart(name, &args[2..]),
        ["run", name, ..] => match experiments::find(name) {
            Some(entry) => (entry.run)(&args[2..]).map_err(|e| e.to_string()),
            None => Err(format!("no driver named {name:?}; see `lab runs`")),
        },
        _ => Err(USAGE.to_owned()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
