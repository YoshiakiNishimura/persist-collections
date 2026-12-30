//! Value placement independent of the snapshot codec. Use a dedicated, trusted
//! directory and a distinct schema number for each type and codec revision.
//! References are immutable. Keep their backing store with the parent collection.
//! Publishing the reference in that collection is a separate commit.

use crate::{BinaryValue, DurableBPlusTree, MapChange, SnapshotFormat};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{self, Write},
    marker::PhantomData,
    path::{Path, PathBuf},
};

/// The stored form can itself be a collection element.
pub trait ValueRepresentation<T> {
    type Stored;
    fn store(&mut self, value: T) -> io::Result<Self::Stored>;
    fn resolve(&self, stored: &Self::Stored) -> io::Result<T>;
}

/// Keep the original Rust value inline.
pub struct Direct;
impl<T: Clone> ValueRepresentation<T> for Direct {
    type Stored = T;
    fn store(&mut self, value: T) -> io::Result<T> {
        Ok(value)
    }
    fn resolve(&self, stored: &T) -> io::Result<T> {
        Ok(stored.clone())
    }
}

type Hash = [u8; 32];
type Marker<T, F> = PhantomData<fn() -> (T, F)>;

/// A typed locator. Only the schema, address and SHA-256 digest are serialized.
#[derive(Serialize, Deserialize)]
#[serde(bound(serialize = "A: Serialize", deserialize = "A: Deserialize<'de>"))]
pub struct Reference<T, F, A> {
    schema: u64,
    address: A,
    digest: Hash,
    #[serde(skip)]
    marker: Marker<T, F>,
}
impl<T, F, A: Copy> Copy for Reference<T, F, A> {}
impl<T, F, A: Copy> Clone for Reference<T, F, A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, F: SnapshotFormat, A> Reference<T, F, A> {
    fn new(schema: u64, address: A, digest: Hash) -> Self {
        Self {
            schema,
            address,
            digest,
            marker: PhantomData,
        }
    }
    fn check(&self, schema: u64) -> io::Result<()> {
        if schema != self.schema {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "value schema mismatch",
            ));
        }
        Ok(())
    }
    fn decode(&self, bytes: &[u8]) -> io::Result<T>
    where
        T: DeserializeOwned,
    {
        if Hash::from(Sha256::digest(bytes)) != self.digest {
            return Err(invalid_content());
        }
        F::decode_slice(bytes)
    }
}
fn invalid_content() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "value content mismatch")
}
fn encode<F: SnapshotFormat>(value: &impl Serialize) -> io::Result<(Vec<u8>, Hash)> {
    let mut bytes = Vec::new();
    F::encode(&mut bytes, value)?;
    let digest = Sha256::digest(&bytes).into();
    Ok((bytes, digest))
}

/// Append values to a dedicated durable B+ tree. Its page size limits apply.
pub struct Internal<T, F> {
    tree: DurableBPlusTree<u64, BinaryValue, F>,
    schema: u64,
    marker: PhantomData<fn() -> T>,
}
impl<T, F: SnapshotFormat> Internal<T, F> {
    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        Ok(Self {
            tree: DurableBPlusTree::open(directory, schema)?,
            schema,
            marker: PhantomData,
        })
    }
    /// Refresh after another writer committed.
    pub fn refresh(&mut self) -> io::Result<()> {
        self.tree.refresh()
    }
}
impl<T: Serialize + DeserializeOwned, F: SnapshotFormat> ValueRepresentation<T> for Internal<T, F> {
    type Stored = Reference<T, F, u64>;
    fn store(&mut self, value: T) -> io::Result<Self::Stored> {
        let (bytes, digest) = encode::<F>(&value)?;
        let generation = self.tree.generation();
        let key = generation
            .checked_add(1)
            .ok_or_else(|| io::Error::other("address space exhausted"))?;
        if self.tree.get(&key)?.is_some() {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        self.tree.publish(
            generation,
            [MapChange::Associate {
                key,
                value: BinaryValue(bytes),
            }],
        )?;
        Ok(Reference::new(self.schema, key, digest))
    }
    fn resolve(&self, r: &Self::Stored) -> io::Result<T> {
        r.check(self.schema)?;
        let value = self.tree.get(&r.address)?.ok_or(io::ErrorKind::NotFound)?;
        r.decode(&value.0)
    }
}

/// Immutable files with opaque random names.
pub type External<T, F> = FileValues<T, F, [u8; 16]>;
/// Immutable files named by SHA-256 of the encoded bytes.
pub type ContentAddressed<T, F> = FileValues<T, F, ()>;

pub struct FileValues<T, F, A> {
    root: PathBuf,
    schema: u64,
    marker: Marker<T, (F, A)>,
}
impl<T, F: SnapshotFormat, A> FileValues<T, F, A> {
    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        fs::create_dir_all(&directory)?;
        Ok(Self {
            root: directory.as_ref().canonicalize()?,
            schema,
            marker: PhantomData,
        })
    }
    fn publish(&self, path: &Path, bytes: &[u8], reuse: bool) -> io::Result<()> {
        let mut tmp = tempfile::NamedTempFile::new_in(&self.root)?;
        tmp.write_all(bytes)?;
        tmp.as_file().sync_all()?;
        match tmp.persist_noclobber(path) {
            Ok(_) => (),
            Err(e) if reuse && e.error.kind() == io::ErrorKind::AlreadyExists => {
                if fs::read(path)? != bytes {
                    return Err(invalid_content());
                }
            }
            Err(e) => return Err(e.error),
        }
        #[cfg(unix)]
        fs::File::open(&self.root)?.sync_all()?;
        Ok(())
    }
}
impl<T, F: SnapshotFormat> External<T, F> {
    pub fn path_for(&self, r: &Reference<T, F, [u8; 16]>) -> PathBuf {
        self.root
            .join(format!("external-{:032x}", u128::from_be_bytes(r.address)))
    }
}
impl<T: Serialize + DeserializeOwned, F: SnapshotFormat> ValueRepresentation<T> for External<T, F> {
    type Stored = Reference<T, F, [u8; 16]>;
    fn store(&mut self, value: T) -> io::Result<Self::Stored> {
        let (bytes, digest) = encode::<F>(&value)?;
        let mut id = [0; 16];
        getrandom::fill(&mut id).map_err(|e| io::Error::other(e.to_string()))?;
        let r = Reference::new(self.schema, id, digest);
        self.publish(&self.path_for(&r), &bytes, false)?;
        Ok(r)
    }
    fn resolve(&self, r: &Self::Stored) -> io::Result<T> {
        r.check(self.schema)?;
        r.decode(&fs::read(self.path_for(r))?)
    }
}
impl<T, F: SnapshotFormat> ContentAddressed<T, F> {
    pub fn path_for(&self, r: &Reference<T, F, ()>) -> PathBuf {
        use std::fmt::Write;
        let mut name = String::from("sha256-");
        for byte in r.digest {
            write!(name, "{byte:02x}").unwrap();
        }
        self.root.join(name)
    }
}
impl<T: Serialize + DeserializeOwned, F: SnapshotFormat> ValueRepresentation<T>
    for ContentAddressed<T, F>
{
    type Stored = Reference<T, F, ()>;
    fn store(&mut self, value: T) -> io::Result<Self::Stored> {
        let (bytes, digest) = encode::<F>(&value)?;
        let r = Reference::new(self.schema, (), digest);
        self.publish(&self.path_for(&r), &bytes, true)?;
        Ok(r)
    }
    fn resolve(&self, r: &Self::Stored) -> io::Result<T> {
        r.check(self.schema)?;
        r.decode(&fs::read(self.path_for(r))?)
    }
}
