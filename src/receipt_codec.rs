//! Versioned binary receipts for [crate::ReplicatedBytes::open_with_receipts].
//! Framing detects truncation, not arbitrary corruption or missing attempts.
//! Keep the trusted initial generation and store identity separately.
use persist_collections_proof_kernel::replica::{
    ReceiptCursor, receipt_body, receipt_prepend, receipt_split,
};
use std::io;

const HEADER: &[u8] = &[b'R', 1];

/// Encode ordered reservations and confirmations, ending with a mandatory terminator.
pub fn encode(slots: &[Option<u64>]) -> Vec<u8> {
    let mut out = HEADER.to_vec();
    for slot in slots {
        match slot {
            None => out.push(0),
            Some(n) => {
                out.push(1);
                let mut value = *n;
                for _ in 0..8 {
                    let (byte, higher) = receipt_split(value);
                    out.push(byte);
                    value = higher;
                }
            }
        }
    }
    out.push(255);
    out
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
        remaining: bytes.strip_prefix(HEADER).ok_or_else(invalid)?,
        out: Vec::new(),
        error: None,
    };
    if receipt_body(&mut cursor, max_slots) {
        Ok(cursor.out)
    } else {
        Err(cursor.error.unwrap_or_else(invalid))
    }
}

struct Decoder<'a> {
    remaining: &'a [u8],
    out: Vec<Option<u64>>,
    error: Option<io::Error>,
}

impl ReceiptCursor for Decoder<'_> {
    fn next_tag(&mut self) -> Option<(u8, usize)> {
        let (&byte, tail) = self.remaining.split_first()?;
        self.remaining = tail;
        Some((byte, tail.len()))
    }

    fn word(&mut self) -> Option<u64> {
        let (word, rest) = self.remaining.split_first_chunk::<8>()?;
        self.remaining = rest;
        word.iter()
            .rev()
            .try_fold(0, |n, &byte| receipt_prepend(byte, n))
    }

    fn push_slot(&mut self, slot: Option<u64>) -> bool {
        if let Err(error) = self.out.try_reserve(1) {
            self.error = Some(io::Error::other(error));
            return false;
        }
        self.out.push(slot);
        true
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
