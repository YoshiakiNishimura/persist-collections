use persist_collections_proof_kernel::replica::*;

#[test]
fn selection_matches_feasible_minimum() {
    for mask in 0..16 {
        for active in 0..4 {
            for scores in [
                [7, 7, 7, 7],
                [9, 5, 5, 8],
                [u64::MAX, 1, 0, 4],
                [u64::MAX; 4],
            ] {
                let fits = |i: usize| mask & (1 << i) != 0;
                let got = (0..4).fold(None, |best, i| {
                    offer(
                        best,
                        i,
                        scores[i],
                        i == active,
                        if fits(i) { 5 } else { 6 },
                        5,
                    )
                });
                let expected = (0..4)
                    .filter(|&i| fits(i))
                    .min_by_key(|&i| (scores[i], i != active))
                    .map(|i| (i, scores[i]));
                assert_eq!(got, expected);
            }
        }
    }
}

#[test]
fn rebase_rollover_and_saturation() {
    let size = 4096 * 8;
    assert_eq!(page(true, size, 8, 1).payload, size);
    assert_eq!(page(false, size, 8, 1).payload, 4096);
    let last = log(size, 32, size, 1);
    assert_eq!(last.parts, 33);
    let next = log(size, last.parts, last.retained, 1);
    assert_eq!((next.parts, next.retained), (1, size));
    assert_eq!(patch(size, true, size, 1).payload, size);
    assert_eq!(patch(size, false, size, 1).payload, 1);
    for x in [0, 1, 4096, u64::MAX] {
        for y in [0, 1, 4096, u64::MAX] {
            assert_eq!(scale(x, y), x.saturating_mul(y));
            assert_eq!(
                score(x, y, x, y),
                x.saturating_add(y.saturating_mul(4096))
                    .saturating_add(x.saturating_mul(y))
            );
        }
    }
}

struct Input<I>(I);
impl<I: Iterator> persist_collections_proof_kernel::folding::Source for Input<I> {
    type Item = I::Item;
    fn next_item(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}

#[test]
fn observation_prediction_and_capacity_edges() {
    for elapsed in [0, 1, 2, 3, 4, 999, u64::MAX] {
        for prior in [None, Some(0), Some(1), Some(u64::MAX)] {
            let d = smooth(prior, elapsed);
            assert_eq!(
                d,
                prior.map_or(elapsed.max(1), |v| v
                    .saturating_mul(3)
                    .saturating_add(elapsed.max(1))
                    .div_ceil(4))
            );
            for h in [0, 1, 31, 32, 33, u64::MAX] {
                assert_eq!(predict(h, d), h.div_ceil(d).clamp(1, 32));
                assert_eq!(
                    budget(h, 4096, elapsed, d),
                    h.saturating_mul(4096).saturating_sub(elapsed).min(d)
                );
            }
        }
    }
    for mask in 0..256 {
        let bits = (0..8).map(|i| mask & (1 << i) != 0);
        assert_eq!(
            common(Input(bits.clone())),
            bits.clone().take_while(|&b| b).count() as u64
        );
        assert_eq!(
            touched(Input(bits.clone())),
            bits.filter(|b| !*b).count() as u64
        );
    }
}

#[test]
fn every_publication_cut() {
    struct Device {
        calls: Vec<usize>,
        fail: usize,
    }
    impl Publication for Device {
        fn run(&mut self, op: Barrier) -> bool {
            use Barrier::*;
            self.calls.push(match op {
                Stage => 0,
                Slot(i) => i + 1,
                SyncStage => 6,
                Rename => 7,
                SyncParent => 8,
                Retire => 9,
            });
            self.calls.len() != self.fail
        }
    }
    for five in [false, true] {
        let trace = if five {
            vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
        } else {
            vec![0, 1, 2, 3, 6, 7, 8, 9]
        };
        for fail in 1..=trace.len() + 1 {
            let mut d = Device {
                calls: vec![],
                fail,
            };
            let result = publish(&mut d, five);
            assert_eq!(d.calls, trace[..fail.min(trace.len())]);
            assert!(match result {
                Outcome::Rejected => fail < trace.len() - 1,
                Outcome::Uncertain => fail == trace.len() - 1,
                Outcome::Published => fail >= trace.len(),
            });
        }
    }
}

#[test]
fn ranges_and_drift() {
    for a in 0..9 {
        for b in 0..9 {
            for l in 0..10 {
                for r in 0..10 {
                    assert_eq!(bounds(a, b, l, r), (l + r <= a.min(b)).then(|| (l, b - r)));
                }
            }
        }
    }
    assert_eq!(drift(10, 4, 7, Some((2, usize::MAX))), 10);
    assert_eq!(drift(10, 4, 7, None), 3);
}

#[test]
fn compare_slice_sources_to_standard_iterators() {
    for len in [0, 1, 4095, 4096, 4097, 8192, 8193] {
        let old = vec![7; len];
        for n in [0, 1, 4095, 4096, 4097, 8192, 8193] {
            for pos in [0, 1, 4095, 4096, 8191, n] {
                let mut new = vec![7; n];
                if pos < n {
                    new[pos] = 9;
                }
                let l = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
                let r = old[l..]
                    .iter()
                    .rev()
                    .zip(new[l..].iter().rev())
                    .take_while(|(a, b)| a == b)
                    .count();
                assert_eq!(edges(&old, &new), (l, r));
                let expected = new
                    .chunks(4096)
                    .enumerate()
                    .filter(|(i, p)| old.chunks(4096).nth(*i) != Some(*p))
                    .count();
                assert_eq!(changed_pages(&old, &new), expected as u64);
            }
        }
    }
}

#[test]
fn replay_and_recovery_boundaries() {
    assert_eq!(base_delta(b"", b"new"), None);
    assert_eq!(base_delta(b"aa", b"a"), Some((2, 0)));
    assert_eq!(base_delta(b"old", b"oXYZd"), Some((3, 3)));
    assert_eq!(replay_window(5, 2, 3, 4, 5, 5), Some(2));
    for (l, r, o) in [(3, 3, 5), (0, 6, 5), (0, 1, 4), (0, 1, 6)] {
        assert_eq!(replay_window(5, l, r, 4, o, 5), None);
    }
    for order in [[1, 3, 2], [3, 1, 2], [2, 1, 3]] {
        assert_eq!(
            newest(Input(order.into_iter().map(|n| (n, n + 10)))),
            Some((3, 13))
        );
    }
}

#[test]
fn private_slot_faults() {
    use persist_collections_proof_kernel::writing::{Attempt, Sink};
    struct File {
        create_ok: bool,
        limit: usize,
        bytes: Vec<u8>,
        sync_ok: bool,
        syncs: usize,
    }
    impl PrivateSlot for File {
        fn create(&mut self) -> bool {
            self.create_ok
        }
    }
    impl SlotFile for File {
        fn sync(&mut self) -> bool {
            self.syncs += 1;
            self.sync_ok
        }
    }
    impl Sink for File {
        fn attempt(&mut self, b: &[u8]) -> Attempt {
            if self.bytes.len() >= self.limit {
                return Attempt::Error;
            }
            self.bytes.push(b[0]);
            Attempt::Written(1)
        }
    }
    for limit in 0..=9 {
        for create_ok in [false, true] {
            for sync_ok in [false, true] {
                let mut f = File {
                    limit,
                    create_ok,
                    sync_ok,
                    bytes: vec![],
                    syncs: 0,
                };
                assert_eq!(
                    stage_slot(&mut f, b"abc", b"def", b"ghi"),
                    create_ok && limit == 9 && sync_ok
                );
                assert_eq!(f.syncs, usize::from(create_ok && limit == 9));
                assert_eq!(f.bytes, &b"abcdefghi"[..if create_ok { limit } else { 0 }]);
            }
        }
    }
    // A complete, decodable envelope may still be private after sync failure.
    struct Fixed;
    impl Checksum for Fixed {
        fn digest(&self, _: &[u8]) -> u32 {
            0x12345678
        }
    }
    let tag = b"gen-00000000000000000001-3";
    let body = b"opaque";
    let crc = trailer(Fixed.digest(b""));
    let wire = [&tag[..], body, &crc].concat();
    for limit in 0..=wire.len() {
        for sync_ok in [false, true] {
            let mut file = File {
                create_ok: true,
                limit,
                bytes: vec![],
                sync_ok,
                syncs: 0,
            };
            let staged = stage_slot(&mut file, tag, body, &crc);
            assert_eq!(file.bytes, wire[..limit]);
            assert_eq!(staged, limit == wire.len() && sync_ok);
            if limit == wire.len() {
                assert_eq!(open_envelope(&file.bytes, tag, &Fixed), Some(&body[..]));
            }
        }
    }
}

#[test]
fn strict_majority_exhaustive_missing_and_torn() {
    let pool = [
        None,
        Some(vec![]),
        Some(vec![1]),
        Some(vec![1, 2]),
        Some(vec![1, 3]),
    ];
    for width in [3, 5] {
        for mut code in 0..pool.len().pow(width) {
            let slots: Vec<_> = (0..width)
                .map(|_| {
                    let value = pool[code % pool.len()].clone();
                    code /= pool.len();
                    value
                })
                .collect();
            let expected = slots.iter().position(|x| {
                x.is_some() && slots.iter().filter(|y| *y == x).count() > slots.len() / 2
            });
            assert_eq!(majority(&slots, width == 5), expected);
            assert_eq!(majority(&slots, width != 5), None);
        }
    }
}

#[test]
fn replay_lengths_match_actual_splices() {
    for size in 0usize..=8 {
        for left in 0..=10 {
            for right in 0..=10 {
                for added in 0..=8 {
                    let window = replay_window(size, left, right, 2, 3, 4);
                    assert_eq!(window.is_some(), left + right <= size);
                    if let Some(end) = window {
                        let mut bytes = vec![1u8; size];
                        bytes.splice(left..end, vec![2; added]);
                        assert_eq!(bytes.len(), left + added + right);
                        assert_eq!(
                            bytes,
                            [vec![1; left], vec![2; added], vec![1; right]].concat()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn manifest_limits() {
    for n in (0..=34).chain([usize::MAX]) {
        assert_eq!(replay_count(n, true), (1..=2).contains(&n));
        assert_eq!(replay_count(n, false), (1..=33).contains(&n));
    }
    for head in [0, 1, 2, u64::MAX] {
        for origin in [0, 1, 2, u64::MAX] {
            assert_eq!(valid_origin(origin, head), (1..=head).contains(&origin));
        }
    }
}

#[test]
fn strip_frame_matches_standard_slice() {
    let bytes: Vec<u8> = (0..32).collect();
    for end in 0..=32 {
        for n in 0..=32 {
            let input = &bytes[..end];
            let mut tag = bytes[..n].to_vec();
            for mismatch in 0..=n {
                if mismatch < n {
                    tag[mismatch] ^= 255;
                }
                for len in [0, end.saturating_sub(n), 32, usize::MAX] {
                    assert_eq!(
                        strip_frame(input, &tag, len),
                        input.strip_prefix(&tag[..]).filter(|b| b.len() == len)
                    );
                }
                if mismatch < n {
                    tag[mismatch] ^= 255;
                }
            }
        }
    }
}

#[test]
fn frame_tag_matches_wire_format() {
    for origin in (0..64).map(|i| 1u64 << i).chain([0, u64::MAX]) {
        for index in (0..usize::BITS).map(|i| 1usize << i).chain([0, usize::MAX]) {
            let tag = frame_tag(origin, index);
            assert_eq!(tag[..8], origin.to_le_bytes());
            assert_eq!(tag[8..], (index as u64).to_le_bytes());
        }
    }
}

#[test]
fn checked_frame_size_and_base_offsets() {
    for n in [0, 1, usize::MAX - 16, usize::MAX - 15, usize::MAX] {
        assert_eq!(frame_len(n), n.checked_add(16));
        for m in [0, 1, usize::MAX] {
            assert_eq!(valid_base(n, m), (n, m) == (0, 0));
        }
    }
}

#[test]
fn page_layout_extremes() {
    for total in [0, 1, 4095, 4096, 4097, 8192, usize::MAX - 4095, usize::MAX] {
        let count = total.div_ceil(4096);
        for i in [0, 1, count.saturating_sub(1), count, count + 1, usize::MAX] {
            assert_eq!(valid_page_count(total, i), count == i);
            assert_eq!(final_len(i, total), i == total);
            for len in [0, 1, 4095, 4096, total % 4096, usize::MAX] {
                assert_eq!(
                    valid_page_len(total, i, len),
                    i < count && len == 4096.min(total - i * 4096)
                );
            }
        }
    }
}

#[test]
fn history_sum_fits_platform_exactly() {
    use persist_collections_proof_kernel::folding;
    let max = usize::MAX as u64;
    for lengths in [
        vec![],
        vec![max],
        vec![max - 1, 1],
        vec![max, 1],
        vec![max; 33],
    ] {
        let exact: u128 = lengths.iter().copied().map(u128::from).sum();
        let measured =
            folding::sum(Input(lengths.into_iter())).and_then(|n| usize::try_from(n).ok());
        assert_eq!(measured, usize::try_from(exact).ok());
    }
}

#[test]
fn size_quorum_matches_reference() {
    let choices = [None, Some(0), Some(17), Some(u64::MAX)];
    for width in 0..=6 {
        for mut code in 0..4usize.pow(width) {
            let sizes: Vec<_> = (0..width)
                .map(|_| {
                    let item = choices[code % 4];
                    code /= 4;
                    item
                })
                .collect();
            for five in [false, true] {
                let expected = sizes.iter().flatten().copied().find(|n| {
                    sizes.len() == if five { 5 } else { 3 }
                        && sizes.iter().filter(|s| **s == Some(*n)).count() > sizes.len() / 2
                });
                assert_eq!(majority_size(&sizes, five), expected);
            }
        }
    }
}

#[test]
fn envelope_matches_native_trailer_and_prefix() {
    struct Fixed(u32);
    impl Checksum for Fixed {
        fn digest(&self, _: &[u8]) -> u32 {
            self.0
        }
    }
    for word in (0..32).map(|i| 1u32 << i).chain([0, u32::MAX, 0x12345678]) {
        assert_eq!(trailer(word), word.to_le_bytes());
        for name in [&b""[..], b"gen", b"gen-00000000000000000001-3"] {
            for body in [&b""[..], b"\x00\xffabc"] {
                let mut wire = [name, body, &word.to_le_bytes()].concat();
                assert_eq!(open_envelope(&wire, name, &Fixed(word)), Some(body));
                assert_eq!(open_envelope(&wire, b"other", &Fixed(word)), None);
                for n in 0..4 {
                    assert_eq!(open_envelope(&wire[..n], name, &Fixed(word)), None);
                    let j = wire.len() - 1 - n;
                    wire[j] ^= 1;
                    assert_eq!(open_envelope(&wire, name, &Fixed(word)), None);
                    wire[j] ^= 1;
                }
            }
        }
    }
}

#[test]
fn checksum_split_preserves_both_inputs() {
    let bytes: Vec<u8> = (0..=255).collect();
    for len in 0..=bytes.len() {
        let content = &bytes[..len];
        for header in (0..=bytes.len()).chain([usize::MAX]) {
            assert_eq!(
                checksum_parts(content, header),
                content.split_at(len.min(header))
            );
        }
    }
}

#[test]
fn pair_checksum_observes_identical_boundaries() {
    struct Boundary;
    impl PairChecksum for Boundary {
        fn pair(&self, header: &[u8], body: &[u8]) -> u32 {
            assert_eq!(header, b"head");
            assert_eq!(body, b"data");
            0xfedcba98
        }
    }
    let sum = seal_trailer(&Boundary, b"head", b"data");
    let wire = [&b"headdata"[..], &sum].concat();
    assert_eq!(open_sealed(Boundary, &wire, b"head"), Some(&b"data"[..]));
}

#[test]
fn emitted_pages_match_chunks_and_stop_at_first_error() {
    #[derive(Default)]
    struct Trace {
        fail: usize,
        calls: Vec<Vec<u8>>,
    }
    impl PageSink<usize> for Trace {
        fn emit(&mut self, block: &[u8]) -> Result<(), usize> {
            let i = self.calls.len();
            self.calls.push(block.to_vec());
            if i == self.fail {
                Err(i)
            } else {
                Ok(())
            }
        }
    }
    for n in [0, 1, 4095, 4096, 4097, 8192, 8193, 16387] {
        let bytes: Vec<_> = (0..n).map(|i| (i % 251) as u8).collect();
        let chunks = bytes.chunks(4096).collect::<Vec<_>>();
        for fail in 0..=chunks.len() {
            let mut trace = Trace {
                fail,
                ..Trace::default()
            };
            let result = emit_pages(&mut trace, &bytes);
            assert_eq!(
                result,
                if fail < chunks.len() {
                    Err(fail)
                } else {
                    Ok(())
                }
            );
            assert_eq!(trace.calls, chunks[..(fail + 1).min(chunks.len())]);
        }
    }
}

#[test]
fn slot_publication_stops_on_unlink_or_write_failure() {
    struct Trace {
        fail: usize,
        fail_remove: bool,
        calls: Vec<(usize, char)>,
    }
    impl UnitSink<usize> for Trace {
        fn link(&mut self, i: usize) -> bool {
            self.calls.push((i, 'l'));
            i == self.fail || i % 2 == 0
        }
        fn matches(&mut self, i: usize) -> bool {
            self.calls.push((i, 'm'));
            i != self.fail
        }
        fn remove(&mut self, i: usize) -> Result<(), usize> {
            self.calls.push((i, 'r'));
            if self.fail_remove {
                Err(i)
            } else {
                Ok(())
            }
        }
        fn write_sync(&mut self, i: usize) -> Result<(), usize> {
            self.calls.push((i, 'w'));
            if i == self.fail {
                Err(i)
            } else {
                Ok(())
            }
        }
    }
    for five in [false, true] {
        let width = if five { 5 } else { 3 };
        for fail in 0..=width {
            for fail_remove in [false, true] {
                let mut sink = Trace {
                    fail,
                    fail_remove,
                    calls: vec![],
                };
                let result = emit_slots(&mut sink, five);
                let mut expected = Vec::new();
                for i in 0..fail {
                    expected.extend([(i, 'l'), (i, if i % 2 == 0 { 'm' } else { 'w' })]);
                }
                if fail < width {
                    expected.extend([(fail, 'l'), (fail, 'm'), (fail, 'r')]);
                    if !fail_remove {
                        expected.push((fail, 'w'));
                    }
                    assert_eq!(result, Err(fail));
                } else {
                    assert_eq!(result, Ok(()));
                }
                assert_eq!(sink.calls, expected);
            }
        }
    }
}

#[test]
fn edits_preserve_bounds_and_never_pull_after_error() {
    struct Log {
        fail: usize,
        seen: Vec<(usize, usize, usize)>,
    }
    impl EditSink<usize, usize> for Log {
        fn emit(&mut self, left: usize, right: usize, body: usize) -> Result<(), usize> {
            self.seen.push((left, right, body));
            if body == self.fail {
                Err(body)
            } else {
                Ok(())
            }
        }
    }
    for n in [0, 1, 2, 32, 33] {
        for fail in 0..=n {
            let mut sink = Log { fail, seen: vec![] };
            let input = (0..n).map(|i| {
                assert!(i <= fail, "pulled after first error");
                (i, 2 * i, i)
            });
            let got = emit_edits(Input(input), &mut sink);
            assert_eq!(got, if fail < n { Err(fail) } else { Ok(()) });
            assert_eq!(
                sink.seen,
                (0..n.min(fail + 1))
                    .map(|i| (i, 2 * i, i))
                    .collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn reuse_requires_complete_positional_edit() {
    for a in [b"".as_slice(), b"ab", b"abc", b"ax"] {
        assert!(!reuse_edit(None, a, 0, 0));
        for b in [b"".as_slice(), b"ab", b"abc", b"ax"] {
            for (l, r) in [(1, 2), (0, 2), (1, usize::MAX)] {
                assert_eq!(
                    reuse_edit(Some((a, l, r)), b, 1, 2),
                    a == b && l == 1 && r == 2
                );
            }
        }
    }
}

#[test]
fn envelope_capacity_includes_the_name_and_checksum() {
    let limit = isize::MAX as usize;
    assert!(fits_envelope(17, limit - 21, limit));
    assert!(!fits_envelope(17, limit - 20, limit));
    assert!(fits_envelope(0, 0, 4));
    assert!(!fits_envelope(0, 0, 3));
    assert!(!fits_envelope(usize::MAX, 1, usize::MAX));
    assert!(!fits_envelope(usize::MAX - 3, 0, usize::MAX));
}

#[test]
fn fallible_scan_preserves_first_tie_and_stops_at_every_error_position() {
    let items = [Some((3, 'a')), None, Some((3, 'b')), Some((1, 'c')), None];
    let clean = items.into_iter().map(Ok::<_, usize>);
    assert_eq!(try_newest(Input(clean)), Ok(Some((3, 'a'))));
    for i in 0..=items.len() {
        let failing = items[..i]
            .iter()
            .copied()
            .map(Ok)
            .chain([Err(i)])
            .chain(std::iter::once_with(|| panic!("unexpected pull")));
        assert_eq!(try_newest(Input(failing)), Err(i));
    }
}

#[test]
fn directory_policy_checks_width_and_records_rejected_numbers() {
    #[derive(Default)]
    struct Seen(std::collections::BTreeSet<u64>);
    impl SeenNumbers for Seen {
        fn insert_number(&mut self, n: u64) -> bool {
            self.0.insert(n)
        }
    }
    for five in [false, true] {
        let mut seen = Seen::default();
        let entry = Some((1, (five, 'p')));
        for (lock, stage) in [(true, false), (false, true)] {
            assert_eq!(
                directory_step(&mut seen, None, lock, stage, true, entry),
                (None, Some(None))
            );
        }
        assert_eq!(
            directory_step(&mut seen, None, false, false, false, entry),
            (None, None)
        );
        assert!(seen.0.is_empty());
        assert_eq!(
            directory_step(&mut seen, None, false, false, true, entry),
            (Some(five), Some(entry))
        );
        let policy = Some(five);
        for value in [None, entry, Some((1, (five, 'd'))), Some((2, (!five, 'l')))] {
            assert_eq!(
                directory_step(&mut seen, policy, false, false, true, value),
                (policy, None)
            );
        }
        assert_eq!(seen.0.into_iter().collect::<Vec<_>>(), [1, 2]);
    }
}

#[test]
fn generation_number_requires_twenty_ascii_digits_and_nonzero_u64() {
    let parse = |s: &[u8]| generation_number(Input(s.iter().copied()), s.len());
    for n in [1, 10, 1 << 63, u64::MAX - 1, u64::MAX] {
        let text = format!("{n:020}");
        assert_eq!(parse(text.as_bytes()), Some(n));
    }
    for invalid in [
        b"".as_slice(),
        b"1",
        b"00000000000000000000",
        b"18446744073709551616",
        b"99999999999999999999",
        b"+0000000000000000001",
        b"000000000000000000001",
    ] {
        assert_eq!(parse(invalid), None);
    }
    for i in 0..20 {
        for b in 0..=255u8 {
            let mut buf = *b"00000000000000000001";
            buf[i] = b;
            let expected = std::str::from_utf8(&buf)
                .ok()
                .filter(|_| b.is_ascii_digit())
                .and_then(|s| s.parse::<u64>().ok())
                .filter(|n| *n != 0);
            assert_eq!(parse(&buf), expected);
        }
    }
}

#[test]
fn lost_rename_stops_before_parent_io() {
    struct Device(Vec<Barrier>);
    impl Perform for Device {
        fn perform(&mut self, op: Barrier) -> Reply {
            let rename = matches!(op, Barrier::Rename);
            self.0.push(op);
            if rename {
                Reply::Lost
            } else {
                Reply::Acknowledged
            }
        }
    }
    for five in [false, true] {
        let mut p = Latched {
            inner: Device(vec![]),
            state: Latch::Clear,
        };
        assert!(matches!(publish(&mut p, five), Outcome::Uncertain));
        assert!(matches!(p.state, Latch::Uncertain));
        assert!(!p.run(Barrier::Retire));
        assert!(matches!(p.inner.0.last(), Some(Barrier::Rename)));
        assert_eq!(p.inner.0.len(), if five { 8 } else { 6 });
    }
}

#[test]
fn stage_metadata_and_navigation_boundaries() {
    for mode in 0..=0o7777 {
        assert_eq!(stage_permissions(7, 7, 42, 42, mode), mode & 0o777 == 0o700);
    }
    assert!(!stage_permissions(1, 2, 3, 3, 0o700));
    assert!(!stage_permissions(1, 1, 3, 4, 0o700));
    assert!(!stable_permissions(1, 0o700, 1, 0o2700));
    assert!(!stable_permissions(1, 0o700, 2, 0o700));
    assert!(same_object((u64::MAX, 1), (u64::MAX, 1)));
    assert!(!same_object((0, 1), (1, 1)));
    assert!(!same_object((1, 0), (1, 1)));
    for a in 0..=255 {
        assert_eq!(navigation_entry(&[a]), a == b'.');
        for b in 0..=255 {
            assert_eq!(navigation_entry(&[a, b]), [a, b] == *b"..");
        }
    }
    assert!(!navigation_entry(b""));
    assert!(!navigation_entry(b"..."));
}

#[test]
fn publication_adapter_preserves_failure_and_distinguishes_lost_ack() {
    assert!(matches!(classify_reply(None), Reply::Acknowledged));
    assert!(matches!(classify_reply(Some(true)), Reply::Lost));
    assert!(matches!(classify_reply(Some(false)), Reply::Rejected));
    for failed in [false, true] {
        assert_eq!(handle_open(failed), !failed);
        assert_eq!(finish_failed(failed, Latch::Clear), failed);
        assert_eq!(finish_failed(failed, Latch::Failed), failed);
        assert!(finish_failed(failed, Latch::Uncertain));
    }
}

#[test]
fn barrier_payload_survives_decoding() {
    assert!(matches!(
        decode_failure::<String>(None),
        (Reply::Acknowledged, None)
    ));
    let payload = String::from("same");
    for lost in [false, true] {
        let error = if lost {
            BarrierError::Lost(payload.clone())
        } else {
            BarrierError::Ordinary(payload.clone())
        };
        let (reply, returned) = decode_failure(Some(error));
        assert!(matches!(
            (reply, lost),
            (Reply::Lost, true) | (Reply::Rejected, false)
        ));
        assert_eq!(returned.as_ref(), Some(&payload));
    }
}

#[test]
fn publication_uncertainty_window() {
    use FailureSite::*;
    for site in [Stage, Slot, SyncStage, Preflight, Retire] {
        assert!(matches!(failure_at(site, 7), BarrierError::Ordinary(7)));
    }
    for site in [Rename, VerifyParent, SyncParent] {
        assert!(matches!(failure_at(site, 7), BarrierError::Lost(7)));
    }
}

#[test]
fn checked_generation_preserves_the_selected_metadata() {
    use OpenDecision::*;
    assert!(matches!(check_generation::<()>(1, None), Missing));
    for minimum in [0, 1, 2, u64::MAX] {
        for number in [0, 1, 2, u64::MAX] {
            let decision = check_generation(minimum, Some((number, String::from("layout"))));
            match decision {
                Accepted(n, layout) => {
                    assert!(minimum > 0 && minimum <= number);
                    assert_eq!((n, layout.as_str()), (number, "layout"));
                }
                Stale(n) => {
                    assert!(minimum == 0 || minimum > number);
                    assert_eq!(n, number);
                }
                Missing => panic!("selected generation was discarded"),
            }
        }
    }
}

#[test]
fn prior_history_gate() {
    for generation in [0, 1, u64::MAX] {
        for same_unit in [false, true] {
            assert!(!use_prior(true, generation, same_unit));
            assert_eq!(
                use_prior(false, generation, same_unit),
                generation != 0 && same_unit
            );
        }
    }
}

#[test]
fn receipt_window_tracks_possible_heads_without_wraparound() {
    let uncertain = receipt_window((4, 4), None);
    assert_eq!(uncertain, (4, 5));
    assert_eq!(receipt_window(uncertain, Some(5)), (5, 5));
    assert_eq!(receipt_window(uncertain, Some(6)), (6, 6));
    assert_eq!(receipt_window((1, u64::MAX), None), (1, u64::MAX));
    for mask in 0..256 {
        let mut state = (1, 1);
        let mut head = 1;
        for i in 0..4 {
            let outcome = (mask >> (2 * i)) & 3;
            head += u64::from(outcome != 0);
            state = receipt_window(state, (outcome >= 2).then_some(head));
            assert!((state.0..=state.1).contains(&head));
        }
    }
}

#[test]
fn receipt_scalars_match_little_endian_and_tag_limits() {
    for n in [0, 1, 255, 256, u64::MAX / 256, u64::MAX] {
        let (byte, higher) = receipt_split(n);
        assert_eq!(byte, n.to_le_bytes()[0]);
        assert_eq!(receipt_prepend(byte, higher), Some(n));
    }
    assert_eq!(receipt_prepend(0, u64::MAX / 256 + 1), None);
    for tag in u8::MIN..=u8::MAX {
        for tail in [0, 1, 7, 8, 9, usize::MAX] {
            for full in [false, true] {
                let valid =
                    (tag == 255 && tail == 0) || (!full && (tag == 0 || (tag == 1 && tail >= 8)));
                assert_eq!(receipt_tag(tag, tail, full), valid.then_some(tag));
            }
        }
    }
}

#[test]
fn receipt_body_stops_on_first_push_or_format_failure() {
    struct Cursor {
        tags: std::vec::IntoIter<(u8, usize)>,
        words: usize,
        attempts: usize,
        fail: usize,
    }
    impl ReceiptCursor for Cursor {
        fn next_tag(&mut self) -> Option<(u8, usize)> {
            self.tags.next()
        }
        fn word(&mut self) -> Option<u64> {
            self.words += 1;
            Some(42)
        }
        fn push_slot(&mut self, slot: Option<u64>) -> bool {
            self.attempts += 1;
            assert_eq!(slot, (self.attempts == 2).then_some(42));
            self.attempts != self.fail
        }
    }
    let script = |fail, last| Cursor {
        tags: vec![(0, 10), (1, 9), (last, 0)].into_iter(),
        words: 0,
        attempts: 0,
        fail,
    };
    for fail in [1, 2] {
        let mut c = script(fail, 99);
        assert!(!receipt_body(&mut c, 2));
        assert_eq!(c.attempts, fail);
        assert_eq!(c.tags.len(), 3 - fail);
        assert_eq!(c.words, fail - 1);
    }
    let mut limited = script(2, 255);
    assert!(!receipt_body(&mut limited, 1));
    assert_eq!((limited.attempts, limited.words), (1, 0));
    let mut complete = script(3, 255);
    assert!(receipt_body(&mut complete, 2));
    assert_eq!((complete.attempts, complete.words), (2, 1));
}

#[test]
fn receipt_slices_consume_exact_prefixes() {
    let input = [82, 1, 1, 255, 2, 3, 4, 5, 6, 7, 128, 0, 255];
    for n in 0..=input.len() {
        let bytes = &input[..n];
        assert_eq!(receipt_header(bytes), bytes.strip_prefix(&[82, 1]));
        assert_eq!(
            receipt_next(bytes),
            bytes.split_first().map(|(&b, tail)| (b, tail.len(), tail))
        );
        assert_eq!(
            receipt_word(bytes),
            bytes
                .split_first_chunk::<8>()
                .map(|(b, tail)| (u64::from_le_bytes(*b), tail))
        );
    }
    for b in 0..=255 {
        assert_eq!(receipt_header(&[b, 1]).is_some(), b == 82);
        assert_eq!(receipt_header(&[82, b]).is_some(), b == 1);
        let mut bytes = [b; 9];
        bytes[8] = 42;
        assert_eq!(
            receipt_word(&bytes),
            Some((u64::from_le_bytes([b; 8]), &bytes[8..]))
        );
    }
}

#[test]
fn receipt_output_is_atomic_on_reservation_failure() {
    let mut out = vec![Some(2), None];
    assert!(!receipt_append(&mut out, Some(3), false));
    assert_eq!(out, [Some(2), None]);
    assert_eq!(receipt_output(false, out.clone()), None);
    assert!(receipt_append(&mut out, Some(3), true));
    assert_eq!(
        receipt_output(true, out),
        Some(vec![Some(2), None, Some(3)])
    );
}

#[test]
fn receipt_reservation_forwards_errors_without_appending() {
    let mut out = vec![None];
    let error = out.try_reserve(usize::MAX).unwrap_err();
    let (success, returned) = receipt_reserved(&mut out, Some(9), Err(error));
    assert!(!success);
    assert!(returned.is_some());
    assert_eq!(out, [None]);
    let reservation = out.try_reserve(1);
    let (success, returned) = receipt_reserved(&mut out, Some(9), reservation);
    assert!(success && returned.is_none());
    assert_eq!(out, [None, Some(9)]);
}

#[test]
fn receipt_encoder_preserves_the_wire_format() {
    assert_eq!(encode_receipts(&[]), [82, 1, 255]);
    let mut expected = vec![82, 1, 0];
    let mut slots = vec![None];
    for value in [0_u64, 1, 256, 0x0807060504030201, u64::MAX] {
        slots.push(Some(value));
        expected.push(1);
        expected.extend_from_slice(&value.to_le_bytes());
    }
    expected.push(255);
    assert_eq!(encode_receipts(&slots), expected);
}

#[test]
fn replay_matches_original_validation_at_boundaries() {
    fn reference(initial: u64, receipts: &[Option<u64>]) -> Option<(u64, u64)> {
        if initial == 0 {
            return None;
        }
        let mut window = (initial, initial);
        for &receipt in receipts {
            if receipt.is_some_and(|head| head <= window.0 || head > window.1.saturating_add(1)) {
                return None;
            }
            window = receipt_window(window, receipt);
        }
        Some(window)
    }

    let choices = [None, Some(0), Some(1), Some(2), Some(3), Some(u64::MAX)];
    for initial in [0, 1, 2, u64::MAX - 1, u64::MAX] {
        for len in 0..=5 {
            for mut code in 0..choices.len().pow(len) {
                let mut slots = Vec::new();
                for _ in 0..len {
                    slots.push(choices[code % choices.len()]);
                    code /= choices.len();
                }
                assert_eq!(replay_receipts(initial, &slots), reference(initial, &slots));
            }
        }
    }
}
