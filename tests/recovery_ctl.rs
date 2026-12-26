use persist_collections::logical::typed::modal::recovery::RecoveryGraph;

#[test]
fn rejects_vacuity_and_one_bad_alternative() {
    assert!(RecoveryGraph::from_cuts::<bool>(&[], |_, v| *v).is_none());
    for cuts in [
        vec![vec![]],
        vec![vec![true], vec![true, false]],
        vec![vec![true], vec![]],
    ] {
        assert!(
            !RecoveryGraph::from_cuts(&cuts, |_, v| *v)
                .unwrap()
                .verified()
        );
    }
}

#[test]
fn rejects_mixed_version_rollback_and_invalid_bounds() {
    let versions = [(1, "old"), (2, "new")];
    for bad in [(2, "old"), (1, "old"), (1, "new")] {
        assert!(
            !RecoveryGraph::from_versions(&[vec![versions[1], bad]], &versions, &[(1, 1)])
                .unwrap()
                .verified()
        );
    }
    assert!(
        RecoveryGraph::from_versions(&[vec![1], vec![0]], &[0, 1], &[(1, 1), (0, 1)]).is_none()
    );
    assert!(RecoveryGraph::from_versions(&[vec![1]], &[0, 1], &[(0, 2)]).is_none());
}

#[cfg(all(feature = "json", feature = "checksum"))]
mod disk {
    use super::*;
    use persist_collections::{CliWal, IdChange, IdRecords, Json, JsonSnapshot};
    use std::{fs, io};

    // Compare both row contents and the allocation cursor. A partially
    // advanced cursor with otherwise correct rows is not a whole version.
    type View = (u64, Vec<(u64, String)>);
    fn view(s: &IdRecords) -> View {
        (
            s.next_id(),
            s.restrict(..)
                .iter()
                .map(|r| (r.id(), r.text().into()))
                .collect(),
        )
    }
    fn check(cuts: &[Vec<View>], bounds: &[(usize, usize)]) {
        let versions = [
            (2, vec![(1, "a".into())]),
            (3, vec![(1, "a".into()), (2, "b".into())]),
        ];
        let graph = RecoveryGraph::from_versions(cuts, &versions, bounds).unwrap();
        assert!(graph.verified());
    }

    #[test]
    fn snapshot_public_name_survives_private_writes() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let file = JsonSnapshot::new(tmp.path().join("records"))?;
        let mut state = IdRecords::empty();
        state.apply(state.prepare_insert("a".into())?)?;
        file.save_value(&state)?;
        let read = || -> io::Result<View> { Ok(view(&file.read_value()?)) };
        state.apply(state.prepare_insert("b".into())?)?;
        let bytes = serde_json::to_vec(&state)?;
        let mut private = vec![];
        for n in 0..=bytes.len() {
            fs::write(tmp.path().join("private"), &bytes[..n])?;
            private.push(read()?);
        }
        let old = read()?;
        file.save_value(&state)?;
        let new = read()?;
        check(
            &[private, vec![old.clone()], vec![old, new], vec![read()?]],
            &[(0, 0), (0, 0), (0, 1), (1, 1)],
        );
        Ok(())
    }

    #[test]
    fn wal_every_tail_and_checkpoint_switch() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let path = tmp.path();
        let log = path.join("changes.wal");
        let open = || CliWal::<Json>::open(path, "json");
        let read = || -> io::Result<View> { Ok(view(&open()?.1)) };
        open()?.0.commit(IdChange::Insert {
            id: 1,
            text: "a",
            next_id: 2,
        })?;
        let start = fs::metadata(&log)?.len() as usize;
        open()?.0.commit(IdChange::Insert {
            id: 2,
            text: "b",
            next_id: 3,
        })?;
        let bytes = fs::read(&log)?;
        let mut tails = vec![];
        for n in start..bytes.len() {
            fs::write(&log, &bytes[..n])?;
            tails.push(read()?);
        }
        fs::write(&log, &bytes)?;
        let synced = read()?;
        let mut pending = tails.clone();
        pending.push(synced.clone());
        let (wal, records) = open()?;
        wal.checkpoint(&records)?;
        let trimmed = read()?;
        fs::write(&log, &bytes)?;
        let retained = read()?;
        check(
            &[
                tails,
                pending,
                vec![synced.clone()],
                vec![synced, retained],
                vec![trimmed],
            ],
            &[(0, 0), (0, 1), (1, 1), (1, 1), (1, 1)],
        );
        Ok(())
    }
}
