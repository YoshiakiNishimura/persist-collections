//! Optional per-commit point reads. Expected bytes are checked outside timing.
use std::{io, time::Instant};
pub(crate) struct Probes {
    data: Vec<u8>,
    count: usize,
    cursor: usize,
    times: Vec<u128>,
}
impl Probes {
    pub(crate) fn load() -> io::Result<Self> {
        let (data, count) = match std::env::var_os("PC_MIX_TRACE") {
            None => (vec![], 0),
            Some(path) => (
                std::fs::read(path)?,
                std::env::var("PC_MIX_COUNT").unwrap().parse().unwrap(),
            ),
        };
        Ok(Self {
            data,
            count,
            cursor: 0,
            times: vec![],
        })
    }
    pub(crate) fn verify<E>(
        &mut self,
        size: usize,
        mut read: impl FnMut(u64) -> Result<Vec<u8>, E>,
    ) -> Result<(), E> {
        self.verify_timed(size, |key| {
            let start = Instant::now();
            let value = read(key)?;
            Ok((value, start.elapsed().as_nanos()))
        })
    }
    pub(crate) fn verify_timed<E>(
        &mut self,
        size: usize,
        mut read: impl FnMut(u64) -> Result<(Vec<u8>, u128), E>,
    ) -> Result<(), E> {
        for _ in 0..self.count {
            let row = &self.data[self.cursor..self.cursor + 8 + size];
            let key = u64::from_le_bytes(row[..8].try_into().unwrap());
            let (value, ns) = read(key)?;
            self.times.push(ns);
            assert_eq!(value, &row[8..]);
            self.cursor += 8 + size;
        }
        Ok(())
    }
    pub(crate) fn report(self) {
        assert_eq!(self.cursor, self.data.len());
        for t in self.times {
            eprintln!("{t}");
        }
    }
}
