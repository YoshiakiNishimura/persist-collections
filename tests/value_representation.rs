use persist_collections::{Direct, ValueRepresentation};

#[test]
fn inline_without_serde() {
    let v = std::sync::Arc::new(42);
    let stored = Direct.store(v.clone()).unwrap();
    assert!(std::sync::Arc::ptr_eq(
        &v,
        &Direct.resolve(&stored).unwrap()
    ));
}

#[cfg(feature = "postcard")]
mod disk {
    use super::*;
    use persist_collections::{ContentAddressed, External, Internal, Postcard, SnapshotFormat};
    use serde::{Serialize, de::DeserializeOwned};
    use std::{
        fs,
        io::{self, ErrorKind},
    };

    type Row = (String, Vec<i32>);
    fn reopen<R: ValueRepresentation<Row>, F: SnapshotFormat>(
        open: impl Fn() -> io::Result<R>,
    ) -> io::Result<()>
    where
        R::Stored: Serialize + DeserializeOwned,
    {
        let mut store = open()?;
        let v = ("東京".into(), vec![-1, 2, 3]);
        let r = store.store(v.clone())?;
        let mut bytes = vec![];
        F::encode(&mut bytes, &r)?;
        let other = store.store(Row::default())?;
        drop(store);
        let store = open()?;
        assert_eq!(store.resolve(&F::decode_slice(&bytes)?)?, v);
        assert_eq!(store.resolve(&other)?, Row::default());
        Ok(())
    }
    #[test]
    fn typed_handles_survive_reopen() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let p = tmp.path();
        reopen::<_, Postcard>(|| Ok(Direct))?;
        reopen::<_, Postcard>(|| Internal::<Row, Postcard>::open(p.join("tree"), 1))?;
        reopen::<_, Postcard>(|| External::<Row, Postcard>::open(p, 1))?;
        reopen::<_, Postcard>(|| ContentAddressed::<Row, Postcard>::open(p, 1))?;
        #[cfg(feature = "json")]
        reopen::<_, persist_collections::Json>(|| {
            External::<Row, persist_collections::Json>::open(p.join("json"), 2)
        })?;
        Ok(())
    }
    #[test]
    fn external_distinct_missing_wrong_schema_and_corrupt() -> io::Result<()> {
        type E = External<String, Postcard>;
        let tmp = tempfile::tempdir()?;
        let mut s = E::open(tmp.path(), 1)?;
        let a = s.store("same".into())?;
        let b = s.store("same".into())?;
        assert_ne!(s.path_for(&a), s.path_for(&b));
        assert_eq!(
            E::open(tmp.path(), 2)?.resolve(&a).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        fs::write(s.path_for(&a), b"broken")?;
        assert_eq!(s.resolve(&a).unwrap_err().kind(), ErrorKind::InvalidData);
        fs::remove_file(s.path_for(&a))?;
        assert_eq!(s.resolve(&a).unwrap_err().kind(), ErrorKind::NotFound);
        assert_eq!(s.resolve(&b)?, "same");
        Ok(())
    }
    #[test]
    fn concurrent_dedup_and_no_clobber() -> io::Result<()> {
        type C = ContentAddressed<u64, Postcard>;
        let tmp = tempfile::tempdir()?;
        let mut s = C::open(tmp.path(), 1)?;
        let mut other = C::open(tmp.path(), 1)?;
        let t = std::thread::spawn(move || other.store(7));
        let a = s.store(7)?;
        let b = t.join().unwrap()?;
        assert_eq!(s.path_for(&a), s.path_for(&b));
        assert_eq!(fs::read_dir(tmp.path())?.count(), 1);
        assert_eq!(s.resolve(&a)?, 7);
        fs::write(s.path_for(&a), b"bad")?;
        assert_eq!(s.store(7).err().unwrap().kind(), ErrorKind::InvalidData);
        assert_eq!(fs::read(s.path_for(&a))?, b"bad");
        assert_eq!(s.resolve(&b).unwrap_err().kind(), ErrorKind::InvalidData);
        Ok(())
    }
    #[test]
    fn stale_tree_cannot_replace_prior_value() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let open = || Internal::<u64, Postcard>::open(tmp.path(), 1);
        let mut a = open()?;
        let mut b = open()?;
        let r = a.store(1)?;
        assert_eq!(b.store(2).err().unwrap().kind(), ErrorKind::WouldBlock);
        b.refresh()?;
        let next = b.store(2)?;
        assert_eq!(b.resolve(&r)?, 1);
        assert_eq!(b.resolve(&next)?, 2);
        Ok(())
    }
}
