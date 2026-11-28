use persist_collections::{
    Associate, AssociateBatch, FiniteOrderedMap, One, PersistentBPlusTree, PersistentBufferedTree,
    PersistentPaCTree, PersistentPackedMemoryMap, PersistentRedBlackTree, PersistentZipZipTree,
    RemoveBatch, RemoveByKey, apply, restrict,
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
    let mut map = M::default();
    for index in 0..ENTRIES {
        let key = (index * 7_919) % 20_011;
        apply(&mut map, Associate { key, value: index }).expect("valid association");
    }
    let insert = started.elapsed();

    let started = Instant::now();
    for key in 0..ENTRIES {
        black_box(restrict(&map, One(key)).next());
    }
    let lookup = started.elapsed();

    let started = Instant::now();
    for key in (0..ENTRIES).step_by(3) {
        apply(&mut map, RemoveByKey(key)).expect("valid removal");
    }
    let remove = started.elapsed();

    println!(
        "{name:24} insert={:>9} lookup={:>9} remove={:>9} remaining={}",
        display(insert),
        display(lookup),
        display(remove),
        restrict(&map, persist_collections::All).count()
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
    let mut map = PersistentPackedMemoryMap::new();
    apply(
        &mut map,
        AssociateBatch(
            (0..ENTRIES)
                .map(|index| {
                    let key = (index * 7_919) % 20_011;
                    (key, index)
                })
                .collect(),
        ),
    )
    .expect("valid batch association");
    let insert = started.elapsed();
    let started = Instant::now();
    apply(&mut map, RemoveBatch((0..ENTRIES).step_by(3).collect())).expect("valid batch removal");
    println!(
        "{:24} insert={:>9} lookup={:>9} remove={:>9} remaining={}",
        "packed memory batch",
        display(insert),
        "    n/a",
        display(started.elapsed()),
        map.len()
    );
}
