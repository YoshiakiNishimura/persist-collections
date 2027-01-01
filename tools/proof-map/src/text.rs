//! Scanning helpers shared by the fact extractors.
//!
//! Every helper is a pure function over `&str`. Positions are byte offsets on
//! character boundaries. The character classes follow the conventions of the
//! page's first generator, so that the same sources give the same page.

/// A character that can be part of an identifier or a number.
pub(crate) fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// White space, including the four ASCII information separators.
pub(crate) fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

pub(crate) fn char_before(text: &str, pos: usize) -> Option<char> {
    text[..pos].chars().next_back()
}

pub(crate) fn char_at(text: &str, pos: usize) -> Option<char> {
    text[pos..].chars().next()
}

/// Whether `pos` lies between a word character and a non-word character.
/// The two ends of the text count as non-word.
pub(crate) fn is_boundary(text: &str, pos: usize) -> bool {
    char_before(text, pos).is_some_and(is_word) != char_at(text, pos).is_some_and(is_word)
}

/// Whether `pos` is the first position of a line.
pub(crate) fn is_line_start(text: &str, pos: usize) -> bool {
    pos == 0 || text.as_bytes()[pos - 1] == b'\n'
}

/// Byte length of the longest prefix whose characters all satisfy `belongs`.
pub(crate) fn run_len(text: &str, belongs: impl Fn(char) -> bool) -> usize {
    text.find(|c| !belongs(c)).unwrap_or(text.len())
}

/// The longest non-empty prefix made of word characters.
pub(crate) fn leading_word(text: &str) -> Option<&str> {
    let len = run_len(text, is_word);
    (len > 0).then(|| &text[..len])
}

/// The first position at or after `pos` that is not white space.
pub(crate) fn skip_spaces(text: &str, pos: usize) -> usize {
    pos + run_len(&text[pos..], is_space)
}

/// Like [`skip_spaces`], but at least one white space character is required.
pub(crate) fn skip_required_spaces(text: &str, pos: usize) -> Option<usize> {
    let end = skip_spaces(text, pos);
    (end > pos).then_some(end)
}

pub(crate) fn trim(text: &str) -> &str {
    text.trim_matches(is_space)
}

/// Offsets of the first character of every line. A line ends at `\n` only.
pub(crate) fn line_starts(text: &str) -> impl Iterator<Item = usize> + '_ {
    std::iter::once(0).chain(text.match_indices('\n').map(|(at, _)| at + 1))
}

/// Every offset at which `needle` occurs, overlapping occurrences included.
pub(crate) fn occurrences<'a>(text: &'a str, needle: &'a str) -> impl Iterator<Item = usize> + 'a {
    let mut from = 0;
    std::iter::from_fn(move || {
        if needle.is_empty() {
            return None;
        }
        let at = from + text[from..].find(needle)?;
        from = at + char_at(text, at).map_or(1, char::len_utf8);
        Some(at)
    })
}

/// Non-overlapping matches of `matcher`, found left to right.
///
/// `matcher(text, pos)` returns a value and the end of the match that starts
/// at `pos`. The search resumes at that end, or one character further when
/// nothing matches at `pos`.
pub(crate) fn leftmost_matches<'a, T>(
    text: &'a str,
    matcher: impl Fn(&'a str, usize) -> Option<(T, usize)>,
) -> Vec<T> {
    let mut found = Vec::new();
    let mut pos = 0;
    loop {
        match matcher(text, pos) {
            Some((value, end)) if end > pos => {
                found.push(value);
                pos = end;
            }
            _ => match char_at(text, pos) {
                Some(c) => pos += c.len_utf8(),
                None => return found,
            },
        }
    }
}

/// Like [`leftmost_matches`], but a match may only start at a line start.
pub(crate) fn line_anchored_matches<'a, T>(
    text: &'a str,
    matcher: impl Fn(&'a str, usize) -> Option<(T, usize)>,
) -> Vec<T> {
    let mut found = Vec::new();
    let mut resume = 0;
    for start in line_starts(text) {
        if start < resume {
            continue;
        }
        if let Some((value, end)) = matcher(text, start) {
            found.push(value);
            resume = end;
        }
    }
    found
}

/// The comment delimiters of one language.
pub(crate) struct CommentSyntax {
    pub block_open: &'static str,
    pub block_close: &'static str,
    pub line: &'static str,
}

pub(crate) const RUST_COMMENTS: CommentSyntax = CommentSyntax {
    block_open: "/*",
    block_close: "*/",
    line: "//",
};

pub(crate) const LEAN_COMMENTS: CommentSyntax = CommentSyntax {
    block_open: "/-",
    block_close: "-/",
    line: "--",
};

/// Removes block comments, then line comments.
///
/// The scan is purely textual: it does not know string literals and does not
/// nest block comments. A block comment ends at the first closer after its
/// opener, and an opener with no closer is left in place. A line comment
/// keeps its line break, so line numbers and line starts are preserved.
pub(crate) fn strip_comments(text: &str, syntax: &CommentSyntax) -> String {
    let mut without_blocks = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find(syntax.block_open) {
        let inside = &rest[open + syntax.block_open.len()..];
        let Some(close) = inside.find(syntax.block_close) else {
            break;
        };
        without_blocks.push_str(&rest[..open]);
        rest = &inside[close + syntax.block_close.len()..];
    }
    without_blocks.push_str(rest);

    let mut stripped = String::with_capacity(without_blocks.len());
    let mut rest = without_blocks.as_str();
    while let Some(start) = rest.find(syntax.line) {
        stripped.push_str(&rest[..start]);
        let comment = &rest[start..];
        rest = &comment[comment.find('\n').unwrap_or(comment.len())..];
    }
    stripped.push_str(rest);
    stripped
}

/// Characters, besides `\r\n`, that end a line for [`split_lines`].
const LINE_BREAKS: [char; 10] = [
    '\n', '\r', '\u{0b}', '\u{0c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}',
];

/// Splits at every Unicode line break. A final line break adds no empty line.
pub(crate) fn split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        match rest.find(LINE_BREAKS) {
            Some(end) => {
                lines.push(&rest[..end]);
                let after = &rest[end..];
                let width = if after.starts_with("\r\n") {
                    2
                } else {
                    char_at(after, 0).map_or(0, char::len_utf8)
                };
                rest = &after[width..];
            }
            None => {
                lines.push(rest);
                rest = "";
            }
        }
    }
    lines
}

/// Turns `\r\n` and a lone `\r` into `\n`.
pub(crate) fn normalize_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Splits at blank lines: a line break, optional white space, a line break.
/// White space after the last line break of a separator stays with the next
/// paragraph.
pub(crate) fn paragraphs(text: &str) -> Vec<&str> {
    let mut blocks = Vec::new();
    let mut block_start = 0;
    let mut pos = 0;
    while let Some(offset) = text[pos..].find('\n') {
        let first_break = pos + offset;
        let run_start = first_break + 1;
        let run = &text[run_start..skip_spaces(text, run_start)];
        match run.rfind('\n') {
            Some(last_break) => {
                blocks.push(&text[block_start..first_break]);
                block_start = run_start + last_break + 1;
                pos = block_start;
            }
            None => pos = run_start,
        }
    }
    blocks.push(&text[block_start..]);
    blocks
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_block_and_line_comments_are_removed() {
        let text = "a /* x\ny */ b // tail\nc /// doc\n";
        assert_eq!(strip_comments(text, &RUST_COMMENTS), "a  b \nc \n");
    }

    #[test]
    fn block_comment_ends_at_first_closer_without_nesting() {
        let text = "a /* x /* y */ z */ b";
        assert_eq!(strip_comments(text, &RUST_COMMENTS), "a  z */ b");
    }

    #[test]
    fn opener_cannot_share_its_star_with_the_closer() {
        assert_eq!(strip_comments("a /*/ b */ c", &RUST_COMMENTS), "a  c");
        assert_eq!(strip_comments("a /*/ b", &RUST_COMMENTS), "a /*/ b");
    }

    #[test]
    fn unterminated_block_is_kept_but_line_comments_still_go() {
        let text = "a /* open\nb // gone\nc";
        assert_eq!(strip_comments(text, &RUST_COMMENTS), "a /* open\nb \nc");
    }

    #[test]
    fn comment_markers_inside_strings_are_not_protected() {
        let text = "let s = \"http://x\"; f();\n";
        assert_eq!(strip_comments(text, &RUST_COMMENTS), "let s = \"http:\n");
    }

    #[test]
    fn lean_doc_block_and_line_comments_are_removed() {
        let text = "/-- doc\nsorry -/\ntheorem t : True := by -- sorry\n  trivial\n";
        assert_eq!(
            strip_comments(text, &LEAN_COMMENTS),
            "\ntheorem t : True := by \n  trivial\n"
        );
    }

    #[test]
    fn lean_block_comment_does_not_nest() {
        let text = "/- a /- b -/ c -/ d";
        assert_eq!(strip_comments(text, &LEAN_COMMENTS), " c -/ d");
    }

    #[test]
    fn boundaries_treat_text_ends_and_unicode_letters() {
        assert!(is_boundary("ab", 0));
        assert!(is_boundary("ab", 2));
        assert!(!is_boundary("ab", 1));
        assert!(!is_boundary("αβ", "α".len()));
        assert!(is_boundary("a'", 1));
        assert!(!is_boundary("a_b", 1));
        assert!(!is_boundary("  ", 1));
    }

    #[test]
    fn occurrences_include_overlaps() {
        assert_eq!(occurrences("aaa", "aa").collect::<Vec<_>>(), [0, 1]);
        assert_eq!(occurrences("abc", "").count(), 0);
    }

    #[test]
    fn leftmost_matches_do_not_overlap() {
        let pairs = leftmost_matches("aaa", |text, pos| {
            text[pos..].starts_with("aa").then_some((pos, pos + 2))
        });
        assert_eq!(pairs, [0]);
    }

    #[test]
    fn line_anchored_matches_skip_starts_inside_a_match() {
        // The first match runs over the second line start.
        let found = line_anchored_matches("\n\nx\nx", |text, pos| {
            let at = skip_spaces(text, pos);
            text[at..].starts_with('x').then_some((at, at + 1))
        });
        assert_eq!(found, [2, 4]);
    }

    #[test]
    fn split_lines_follows_unicode_breaks() {
        assert_eq!(split_lines("a\nb\r\nc\n"), ["a", "b", "c"]);
        assert_eq!(split_lines("a\n\nb"), ["a", "", "b"]);
        assert_eq!(split_lines("a\u{2028}b\u{0c}c"), ["a", "b", "c"]);
        assert!(split_lines("").is_empty());
    }

    #[test]
    fn paragraphs_split_at_blank_lines_only() {
        assert_eq!(paragraphs("a\nb\n\nc"), ["a\nb", "c"]);
        assert_eq!(paragraphs("a  \n \t\n\n  b\n"), ["a  ", "  b\n"]);
        assert_eq!(paragraphs("a\n   b"), ["a\n   b"]);
        assert_eq!(paragraphs("a\n\n"), ["a", ""]);
    }
}
