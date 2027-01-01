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

use crate::SnapshotFormat;
use crc32fast::Hasher;
use persist_collections_proof_kernel::{DecodeBody, EncodeOutput, decode_body, encode_checked};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    io::{self, Read, Write},
    marker::PhantomData,
};

const HEADER: &[u8; 5] = b"PCSC\x01";

/// Wrap a snapshot format with a versioned header and a CRC-32 over its payload.
pub struct Checked<F>(PhantomData<fn() -> F>);

struct Body<'a, F, T>(&'a [u8], PhantomData<fn() -> (F, T)>);

impl<F: SnapshotFormat, T: DeserializeOwned> DecodeBody for Body<'_, F, T> {
    type Value = T;
    type Error = io::Error;

    fn parse(self) -> io::Result<(T, bool)> {
        let mut payload = self.0;
        let value = F::decode_advancing(&mut payload)?;
        Ok((value, payload.is_empty()))
    }

    fn mismatch() -> io::Error {
        invalid("snapshot checksum mismatch")
    }

    fn trailing() -> io::Error {
        invalid("trailing snapshot payload")
    }
}

impl<F: SnapshotFormat> Checked<F> {
    fn header(mut reader: impl Read) -> io::Result<()> {
        let mut header = [0; HEADER.len()];
        reader.read_exact(&mut header)?;
        if &header != HEADER {
            return Err(invalid("invalid checksummed snapshot header or version"));
        }
        Ok(())
    }

    fn verified<T: DeserializeOwned>(bytes: &[u8]) -> io::Result<T> {
        let (payload, trailer) = bytes
            .split_last_chunk::<4>()
            .ok_or_else(|| invalid("missing snapshot checksum"))?;
        decode_body(
            Body::<F, T>(payload, PhantomData),
            crc32fast::hash(payload) == u32::from_le_bytes(*trailer),
        )
    }
}

impl<F: SnapshotFormat> SnapshotFormat for Checked<F> {
    fn decode_slice<T: DeserializeOwned>(mut bytes: &[u8]) -> io::Result<T> {
        Self::header(&mut bytes)?;
        Self::verified(bytes)
    }

    fn decode_advancing<T: DeserializeOwned>(bytes: &mut &[u8]) -> io::Result<T> {
        let value = Self::decode_slice(bytes)?;
        *bytes = &[];
        Ok(value)
    }

    fn decode<T: DeserializeOwned>(mut reader: impl Read) -> io::Result<T> {
        Self::header(&mut reader)?;
        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        Self::verified(&bytes)
    }

    fn encode_into_vec<T: Serialize + ?Sized>(out: &mut Vec<u8>, data: &T) -> io::Result<()> {
        Self::append_buffered(out, data)
    }

    fn encode<T: Serialize + ?Sized>(writer: impl Write, data: &T) -> io::Result<()> {
        encode_checked(&mut Output::<F, _, _> {
            writer,
            data,
            format: PhantomData,
        })
    }
}

struct Output<'a, F, W, T: ?Sized> {
    writer: W,
    data: &'a T,
    format: PhantomData<fn() -> F>,
}

impl<F: SnapshotFormat, W: Write, T: Serialize + ?Sized> EncodeOutput for Output<'_, F, W, T> {
    type Digest = u32;
    type Error = io::Error;

    fn magic(&mut self) -> io::Result<()> {
        self.writer.write_all(HEADER)
    }

    fn body(&mut self) -> io::Result<u32> {
        let mut checksum = ChecksumWriter {
            writer: &mut self.writer,
            hasher: Hasher::new(),
        };
        F::encode(&mut checksum, self.data)?;
        Ok(checksum.hasher.finalize())
    }

    fn trailer(&mut self, digest: u32) -> io::Result<()> {
        self.writer.write_all(&digest.to_le_bytes())
    }
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

struct ChecksumWriter<W> {
    writer: W,
    hasher: Hasher,
}

impl<W: Write> Write for ChecksumWriter<W> {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let len = self.writer.write(data)?;
        let written = data
            .get(..len)
            .ok_or_else(|| invalid("writer reported more bytes than supplied"))?;
        self.hasher.update(written);
        Ok(len)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

// Private materialized records can hash the complete body once, avoiding
// a CRC update per token. The streaming adapter remains available for I/O.
#[cfg(all(unix, feature = "json"))]
impl Checked<crate::Json> {
    pub(crate) fn encode_buffered<T: Serialize + ?Sized>(
        data: &T,
        hint: usize,
    ) -> io::Result<Vec<u8>> {
        let mut bytes = Vec::with_capacity(hint.min(64 * 1024));
        Self::append_buffered(&mut bytes, data)?;
        Ok(bytes)
    }
}

impl<F: SnapshotFormat> Checked<F> {
    // Unpublished batches only. Discard the batch on any encoding error.
    pub(crate) fn append_buffered<T: Serialize + ?Sized>(
        bytes: &mut Vec<u8>,
        data: &T,
    ) -> io::Result<()> {
        struct Buffer<'a, F, T: ?Sized> {
            bytes: &'a mut Vec<u8>,
            format: PhantomData<F>,
            data: &'a T,
        }
        impl<F: SnapshotFormat, T: Serialize + ?Sized> EncodeOutput for Buffer<'_, F, T> {
            type Digest = u32;
            type Error = io::Error;

            fn magic(&mut self) -> io::Result<()> {
                self.bytes.write_all(HEADER)
            }

            fn body(&mut self) -> io::Result<u32> {
                let start = self.bytes.len();
                F::encode(&mut *self.bytes, self.data)?;
                let body = self
                    .bytes
                    .get(start..)
                    .ok_or_else(|| invalid("missing encoded payload"))?;
                Ok(crc32fast::hash(body))
            }

            fn trailer(&mut self, digest: u32) -> io::Result<()> {
                self.bytes.write_all(&digest.to_le_bytes())
            }
        }
        encode_checked(&mut Buffer::<F, T> {
            bytes,
            format: PhantomData,
            data,
        })
    }
}

#[cfg(all(test, any(feature = "json", feature = "postcard", feature = "msgpack")))]
#[test]
fn buffered_records_exclude_prior_frames() -> io::Result<()> {
    fn check<F: SnapshotFormat>() -> io::Result<()> {
        let mut batch = vec![42; 17];
        let mut expected = batch.clone();
        for value in ["", r"a\b", "日本語", &"x".repeat(65537)] {
            Checked::<F>::encode(&mut expected, value)?;
            Checked::<F>::encode_into_vec(&mut batch, value)?;
            assert_eq!(batch, expected);
        }
        Ok(())
    }
    #[cfg(feature = "json")]
    check::<crate::Json>()?;
    #[cfg(feature = "msgpack")]
    check::<crate::MessagePack>()?;
    #[cfg(feature = "postcard")]
    check::<crate::Postcard>()?;
    #[cfg(feature = "json")]
    check::<Checked<crate::Json>>()?;
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn coalesced_postcard_matches_streaming_and_stops_at_errors() -> io::Result<()> {
    use crate::{BufferedFormat, Postcard};
    type Grouped = Checked<BufferedFormat<Postcard>>;
    for n in [0, 1, 8191, 8192, 8193, 65537] {
        let data = vec![42u8; n];
        let mut expected = Vec::new();
        Checked::<Postcard>::encode(&mut expected, &data)?;
        let mut actual = Vec::new();
        Grouped::encode(&mut actual, &data)?;
        assert_eq!(actual, expected);
        assert_eq!(Grouped::decode::<Vec<u8>>(&expected[..])?, data);
        for end in [HEADER.len() + 1, expected.len() - 1] {
            let mut partial = vec![0; end];
            assert!(Grouped::encode(&mut partial[..], &data).is_err());
            assert_eq!(partial, expected[..end]);
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn checked_slice_agrees_with_stream_and_checks_consumption() -> io::Result<()> {
    use crate::Postcard;
    type Format = Checked<Postcard>;
    let rows = vec!["one".to_owned(), "二".to_owned(), "one".to_owned()];
    let mut bytes = Vec::new();
    Format::encode(&mut bytes, &rows)?;
    let mut input = bytes.as_slice();
    assert_eq!(Format::decode_advancing::<Vec<String>>(&mut input)?, rows);
    assert!(input.is_empty());
    let compare = |data: &[u8]| {
        let stream = Format::decode::<Vec<String>>(data).map_err(|e| e.kind());
        let slice = Format::decode_slice::<Vec<String>>(data).map_err(|e| e.kind());
        assert_eq!(stream, slice);
        assert!(slice.is_err());
    };
    for end in 0..bytes.len() {
        compare(&bytes[..end]);
    }
    for index in 0..bytes.len() {
        bytes[index] ^= 1;
        compare(&bytes);
        bytes[index] ^= 1;
    }
    bytes.truncate(bytes.len() - 4);
    bytes.push(0);
    bytes.extend_from_slice(&crc32fast::hash(&bytes[HEADER.len()..]).to_le_bytes());
    compare(&bytes);
    Ok(())
}

#[cfg(test)]
#[test]
fn checked_slice_rejects_unread_bytes_even_with_valid_crc() {
    struct Prefix;
    impl SnapshotFormat for Prefix {
        fn decode<T: DeserializeOwned>(mut reader: impl Read) -> io::Result<T> {
            let mut byte = [0];
            reader.read_exact(&mut byte)?;
            T::deserialize(
                serde::de::value::U8Deserializer::<serde::de::value::Error>::new(byte[0]),
            )
            .map_err(io::Error::other)
        }
        fn encode<T: Serialize + ?Sized>(_: impl Write, _: &T) -> io::Result<()> {
            unreachable!()
        }
    }
    let mut bytes = HEADER.to_vec();
    bytes.extend([1, 2]);
    bytes.extend(crc32fast::hash(&[1, 2]).to_le_bytes());
    for error in [
        Checked::<Prefix>::decode::<u8>(&bytes[..]),
        Checked::<Prefix>::decode_slice::<u8>(&bytes),
    ] {
        assert_eq!(error.unwrap_err().to_string(), "trailing snapshot payload");
    }
}

#[test]
fn excessive_write_count_fails_before_hashing() {
    struct BadWriter;
    impl Write for BadWriter {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Ok(usize::MAX)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut sink = ChecksumWriter {
        writer: BadWriter,
        hasher: Hasher::new(),
    };
    let error = sink.write(b"data").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert_eq!(sink.hasher.finalize(), crc32fast::hash(b""));
}
