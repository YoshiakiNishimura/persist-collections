//! Parts shared by the charts that draw one horizontal bar per compared arm:
//! a checked quotient, paired comparisons, a keyed index of grouped rows and
//! the SVG line of a labelled bar.
use crate::svg::px;
use std::collections::BTreeMap;

/// `numerator / denominator`, refusing a zero denominator. A table whose
/// measured total is zero has no rate or scale, and a chart drawn with an
/// infinite length would mislead.
///
/// # Errors
///
/// When the denominator is zero.
pub fn per(numerator: f64, denominator: f64) -> Result<f64, String> {
    if denominator == 0.0 {
        return Err(format!("cannot divide {numerator} by a zero measurement"));
    }
    Ok(numerator / denominator)
}

/// How many of the paired values satisfy `holds`, pairing by position.
pub fn wins(left: &[f64], right: &[f64], holds: impl Fn(f64, f64) -> bool) -> usize {
    left.iter()
        .zip(right)
        .filter(|(a, b)| holds(**a, **b))
        .count()
}

/// Classes of a grouping, found by key. A missing class is an error that
/// names the key, because every chart expects a complete design.
pub struct Index<'a, K, V>(BTreeMap<&'a K, &'a [V]>);

impl<'a, K: Ord + std::fmt::Debug, V> Index<'a, K, V> {
    pub fn new(classes: impl IntoIterator<Item = (&'a K, &'a [V])>) -> Self {
        Self(classes.into_iter().collect())
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn classes(&self) -> impl Iterator<Item = &'a [V]> + '_ {
        self.0.values().copied()
    }

    /// The rows of one class.
    ///
    /// # Errors
    ///
    /// When no row has this key.
    pub fn get(&self, key: &K) -> Result<&'a [V], String> {
        self.0
            .get(key)
            .copied()
            .ok_or_else(|| format!("no rows for {key:?}"))
    }
}

/// Horizontal positions of a labelled bar: the label, the bar, and the value
/// printed after the end of the bar.
pub struct Bars {
    /// Left edge of the label text.
    pub label_x: i64,
    /// Left edge of every bar.
    pub bar_x: i64,
    /// Distance from the text baseline up to the top of the bar.
    pub rise: i64,
    /// Height of the bar.
    pub thickness: i64,
    /// Space between the end of the bar and the value text.
    pub gap: i64,
}

impl Bars {
    /// One line: the label at baseline `y`, a bar of `length` pixels and the
    /// value text after it.
    pub fn line(&self, y: i64, label: &str, length: f64, color: &str, value: &str) -> String {
        format!(
            r#"<text x="{}" y="{y}">{label}</text><rect x="{}" y="{}" width="{}" height="{}" fill="{color}"/><text x="{}" y="{y}">{value}</text>"#,
            self.label_x,
            self.bar_x,
            y - self.rise,
            px(length),
            self.thickness,
            px((self.bar_x + self.gap) as f64 + length),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extents_quotients_and_bar_lines() {
        assert_eq!(per(1.0, 4.0), Ok(0.25));
        assert!(per(1.0, 0.0).is_err());
        assert_eq!(wins(&[1.0, 5.0, 2.0], &[2.0, 4.0, 3.0], |a, b| a < b), 2);
        let classes = [(1, vec!['a']), (2, vec!['b', 'c'])];
        let index = Index::new(classes.iter().map(|(k, v)| (k, v.as_slice())));
        assert_eq!(index.get(&2), Ok(&['b', 'c'][..]));
        assert!(index.get(&3).is_err());
        let bars = Bars {
            label_x: 16,
            bar_x: 192,
            rise: 18,
            thickness: 22,
            gap: 9,
        };
        assert_eq!(
            bars.line(77, "a / b", 12.5, "#000", "7"),
            r##"<text x="16" y="77">a / b</text><rect x="192" y="59" width="12.5" height="22" fill="#000"/><text x="213.5" y="77">7</text>"##
        );
    }
}
