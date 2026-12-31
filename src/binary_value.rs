use serde::{Deserialize, Deserializer, Serialize, Serializer, de};
use std::fmt;

/// An owned byte vector that uses Serde's bulk byte path.
///
/// Postcard encodes this identically to `Vec<u8>`. Other codecs may
/// distinguish binary values from integer sequences (e.g. MessagePack).
/// Use a distinct schema for those formats. The decoded value owns its
/// bytes, so it can outlive the input buffer and the read session.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BinaryValue(pub Vec<u8>);

impl Serialize for BinaryValue {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(&self.0)
    }
}

impl<'de> Deserialize<'de> for BinaryValue {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct Bytes;
        impl<'de> de::Visitor<'de> for Bytes {
            type Value = BinaryValue;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a byte buffer or a sequence of bytes")
            }
            fn visit_byte_buf<E: de::Error>(self, bytes: Vec<u8>) -> Result<Self::Value, E> {
                Ok(BinaryValue(bytes))
            }
            fn visit_bytes<E: de::Error>(self, bytes: &[u8]) -> Result<Self::Value, E> {
                Ok(BinaryValue(bytes.to_vec()))
            }
            fn visit_seq<A: de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut bytes = Vec::new();
                while let Some(b) = seq.next_element()? {
                    bytes.push(b);
                }
                Ok(BinaryValue(bytes))
            }
        }
        decoder.deserialize_byte_buf(Bytes)
    }
}

#[cfg(all(test, feature = "postcard"))]
mod tests {
    use super::*;
    use crate::{Postcard, SnapshotFormat};

    fn encode<F: SnapshotFormat>(value: &impl Serialize) -> Vec<u8> {
        let mut bytes = Vec::new();
        F::encode(&mut bytes, value).unwrap();
        bytes
    }

    #[test]
    fn bulk_matches_postcard_vectors_and_rejects_bad_frames() {
        for n in [0, 1, 127, 128, 255, 256, 1024, 16383, 16384] {
            let v: Vec<u8> = (0..n).map(|i| i as u8).collect();
            let b = BinaryValue(v.clone());
            let mut data = encode::<Postcard>(&v);
            assert_eq!(data, encode::<Postcard>(&b));
            assert_eq!(Postcard::decode_slice::<BinaryValue>(&data).unwrap(), b);
            assert_eq!(Postcard::decode::<Vec<u8>>(&data[..]).unwrap(), v);
            assert!(Postcard::decode_slice::<BinaryValue>(&data[..data.len() - 1]).is_err());
            data.push(0);
            assert!(Postcard::decode_slice::<BinaryValue>(&data).is_err());
            #[cfg(feature = "json")]
            assert_eq!(
                crate::Json::decode::<BinaryValue>(&encode::<crate::Json>(&b)[..]).unwrap(),
                b
            );
            #[cfg(feature = "msgpack")]
            assert_eq!(
                crate::MessagePack::decode::<BinaryValue>(&encode::<crate::MessagePack>(&b)[..])
                    .unwrap(),
                b
            );
        }
    }
}
