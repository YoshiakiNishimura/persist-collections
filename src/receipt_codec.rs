//! Versioned binary receipts for [crate::ReplicatedBytes::open_with_receipts].
//! Framing detects truncation, not arbitrary corruption or missing attempts.
//! Keep the trusted initial generation and store identity separately.

// Safety lints required for this module. A value that comes from outside is
// checked and reported as an error. An exception needs #[expect] with the
// invariant that makes it safe. Tests are not restricted.
#![cfg_attr(
    not(test),
    deny(
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        clippy::expect_used,
        clippy::indexing_slicing,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use persist_collections_proof_kernel::replica::{
    ReceiptCursor, encode_receipts, encode_receipts_bounded, receipt_body, receipt_header,
    receipt_next, receipt_output, receipt_reserved, receipt_word,
};
use std::io;

/// Encode ordered reservations and confirmations, ending with a mandatory terminator.
pub fn encode(slots: &[Option<u64>]) -> Vec<u8> {
    encode_receipts(slots)
}

/// Return None before encoding if the wire length exceeds the supplied byte
/// limit or Vec's byte limit. This does not handle allocator exhaustion.
pub fn encode_bounded(slots: &[Option<u64>], max_bytes: usize) -> Option<Vec<u8>> {
    encode_receipts_bounded(slots, max_bytes.min(isize::MAX as usize))
}

/// Decode exactly one file. Limit expansion of runs of unconfirmed slots.
/// Receipt ordering and generation checks happen when reopening the store.
pub fn decode(bytes: &[u8], max_slots: usize) -> io::Result<Vec<Option<u64>>> {
    let invalid = || {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid receipt file or slot limit",
        )
    };
    let mut cursor = Decoder {
        remaining: receipt_header(bytes).ok_or_else(invalid)?,
        out: Vec::new(),
        error: None,
    };
    let accepted = receipt_body(&mut cursor, max_slots);
    receipt_output(accepted, cursor.out).ok_or_else(|| cursor.error.unwrap_or_else(invalid))
}

struct Decoder<'a> {
    remaining: &'a [u8],
    out: Vec<Option<u64>>,
    error: Option<io::Error>,
}

impl ReceiptCursor for Decoder<'_> {
    fn next_tag(&mut self) -> Option<(u8, usize)> {
        let (byte, len, tail) = receipt_next(self.remaining)?;
        self.remaining = tail;
        Some((byte, len))
    }

    fn word(&mut self) -> Option<u64> {
        let (word, rest) = receipt_word(self.remaining)?;
        self.remaining = rest;
        Some(word)
    }

    fn push_slot(&mut self, slot: Option<u64>) -> bool {
        let reservation = self.out.try_reserve(1);
        let (success, error) = receipt_reserved(&mut self.out, slot, reservation);
        if let Some(error) = error {
            self.error = Some(io::Error::other(error));
        }
        success
    }
}

#[test]
fn wire_boundaries() {
    let slots = [None, Some(0x0807060504030201), Some(u64::MAX)];
    let bytes = encode(&slots);
    assert_eq!(
        bytes,
        [
            82, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 255, 255, 255, 255, 255, 255, 255, 255, 255
        ]
    );
    assert_eq!(decode(&bytes, 3).unwrap(), slots);
    assert!(decode(&bytes, 2).is_err());
    for n in 0..bytes.len() {
        assert!(decode(&bytes[..n], 3).is_err());
    }
    assert_eq!(decode(&[82, 1, 255], 0).unwrap(), vec![]);
    assert!(decode(&[82, 1, 255, 0], 3).is_err());
    assert!(decode(&[82, 2, 255], 3).is_err());
    for tag in 2..255 {
        assert!(decode(&[82, 1, tag, 255], 3).is_err());
    }
}

#[test]
fn every_accepted_mutation_has_a_unique_encoding() {
    let mut bytes = encode(&[None, Some(0), Some(u64::MAX), None]);
    for i in 0..bytes.len() {
        let original = bytes[i];
        for replacement in u8::MIN..=u8::MAX {
            bytes[i] = replacement;
            if let Ok(slots) = decode(&bytes, bytes.len()) {
                assert_eq!(encode(&slots), bytes);
                assert!(decode(&bytes, slots.len() - 1).is_err());
            }
        }
        bytes[i] = original;
    }
}

#[test]
fn framing_edits_are_rejected_or_round_trip_exactly() {
    let bytes = encode(&[Some(0), None, Some(255), Some(u64::MAX)]);
    let check = |candidate: &[u8]| {
        if let Ok(slots) = decode(candidate, candidate.len()) {
            assert_eq!(encode(&slots), candidate);
        }
    };
    for i in 0..bytes.len() {
        for j in i + 1..=bytes.len() {
            check(&[&bytes[..i], &bytes[j..]].concat());
            check(&[&bytes[..i], &[1, 255, 0], &bytes[j..]].concat());
        }
        for tag in [0, 1, 2, 255] {
            check(&[&bytes[..i], &[tag], &bytes[i..]].concat());
        }
    }
}

#[test]
fn output_order_and_failure_after_growth() {
    let slots: Vec<_> = (1..=4096u64).map(|n| (n % 3 != 0).then_some(n)).collect();
    let mut bytes = encode(&slots);
    assert_eq!(decode(&bytes, slots.len()).unwrap(), slots);
    assert!(decode(&bytes, slots.len() - 1).is_err());
    bytes.pop();
    bytes.push(2);
    let mut cursor = Decoder {
        remaining: receipt_header(&bytes).unwrap(),
        out: Vec::new(),
        error: None,
    };
    assert!(!receipt_body(&mut cursor, slots.len() + 1));
    assert_eq!(cursor.out, slots);
    assert!(cursor.error.is_none());
    assert_eq!(
        decode(&bytes, slots.len() + 1).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
}

#[test]
fn byte_budget_includes_framing_and_all_slot_widths() {
    let slots = [None, Some(u64::MAX), Some(0), None];
    for end in 0..=slots.len() {
        let input = &slots[..end];
        let bytes = encode(input);
        for limit in 0..=bytes.len() + 1 {
            let got = encode_bounded(input, limit);
            assert_eq!(got.as_ref(), (limit >= bytes.len()).then_some(&bytes));
        }
        assert_eq!(encode_bounded(input, usize::MAX), Some(bytes));
    }
}
