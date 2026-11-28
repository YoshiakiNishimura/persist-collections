use persist_collections::{
    FiniteOrderedMap, PersistentBPlusTree, PersistentBufferedTree, PersistentPaCTree,
    PersistentPackedMemoryMap, PersistentRedBlackTree, PersistentZipZipTree,
};
use std::{
    hint::black_box,
    time::{Duration, Instant},
};

const ENTRIES: i32 = 20_000;

fn measure<M>(name: &str)
where
    M: FiniteOrderedMap<i32, i32>,
{
    let started = Instant::now();
    let mut map = M::empty();
    for index in 0..ENTRIES {
        let key = (index * 7_919) % 20_011;
        map = map.with_inserted(key, index);
    }
    let insert = started.elapsed();

    let started = Instant::now();
    for key in 0..ENTRIES {
        black_box(map.get(&key));
    }
    let lookup = started.elapsed();

    let started = Instant::now();
    for key in (0..ENTRIES).step_by(3) {
        map = map.without(&key);
    }
    let remove = started.elapsed();

    println!(
        "{name:24} insert={:>9} lookup={:>9} remove={:>9} remaining={}",
        display(insert),
        display(lookup),
        display(remove),
        map.len()
    );
}

fn display(duration: Duration) -> String {
    format!("{:.3} ms", duration.as_secs_f64() * 1_000.0)
}

fn main() {
    measure::<PersistentRedBlackTree<i32, i32>>("red-black");
    measure::<PersistentPaCTree<i32, i32>>("PaC-tree core");
    measure::<PersistentZipZipTree<i32, i32>>("zip-zip");
    measure::<PersistentBPlusTree<i32, i32>>("B+ tree");
    measure::<PersistentBufferedTree<i32, i32>>("buffered B+ tree");
    measure::<PersistentPackedMemoryMap<i32, i32>>("packed memory array");

    let started = Instant::now();
    let map = PersistentPackedMemoryMap::new().with_inserted_batch((0..ENTRIES).map(|index| {
        let key = (index * 7_919) % 20_011;
        (key, index)
    }));
    let insert = started.elapsed();
    let started = Instant::now();
    let map = map.without_batch((0..ENTRIES).step_by(3));
    println!(
        "{:24} insert={:>9} lookup={:>9} remove={:>9} remaining={}",
        "packed memory batch",
        display(insert),
        "    n/a",
        display(started.elapsed()),
        map.len()
    );
}
