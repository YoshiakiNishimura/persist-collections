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
        let value = F::decode(&mut payload)?;
        Ok((value, payload.is_empty()))
    }

    fn mismatch() -> io::Error {
        invalid("snapshot checksum mismatch")
    }

    fn trailing() -> io::Error {
        invalid("trailing snapshot payload")
    }
}

impl<F: SnapshotFormat> SnapshotFormat for Checked<F> {
    fn decode<T: DeserializeOwned>(mut reader: impl Read) -> io::Result<T> {
        let mut header = [0; HEADER.len()];
        reader.read_exact(&mut header)?;
        if &header != HEADER {
            return Err(invalid("invalid checksummed snapshot header or version"));
        }

        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        let (payload, trailer) = bytes
            .split_last_chunk::<4>()
            .ok_or_else(|| invalid("missing snapshot checksum"))?;
        decode_body(
            Body::<F, T>(payload, PhantomData),
            crc32fast::hash(payload) == u32::from_le_bytes(*trailer),
        )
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
        self.hasher.update(&data[..len]);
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
        struct Buffer<'a, T: ?Sized> {
            bytes: Vec<u8>,
            data: &'a T,
        }
        impl<T: Serialize + ?Sized> EncodeOutput for Buffer<'_, T> {
            type Digest = u32;
            type Error = io::Error;

            fn magic(&mut self) -> io::Result<()> {
                self.bytes.write_all(HEADER)
            }

            fn body(&mut self) -> io::Result<u32> {
                let start = self.bytes.len();
                crate::Json::encode(&mut self.bytes, self.data)?;
                Ok(crc32fast::hash(&self.bytes[start..]))
            }

            fn trailer(&mut self, digest: u32) -> io::Result<()> {
                self.bytes.write_all(&digest.to_le_bytes())
            }
        }
        let mut output = Buffer {
            bytes: Vec::with_capacity(hint.min(64 * 1024)),
            data,
        };
        encode_checked(&mut output)?;
        Ok(output.bytes)
    }
}
