//! Ordered secondary indexes that carry the fields needed by a query.
use std::{
    collections::{BTreeMap, btree_map::Entry},
    io,
};

/// Project rows into an ordered covering index, rejecting duplicate keys.
///
/// Include a unique tie breaker such as the primary key when a secondary
/// field repeats. The caller chooses the representation and publishes index
/// updates and counts with the corresponding base rows. This function does
/// not synchronize a separately stored index.
///
/// ```
/// use persist_collections::build_covering_index;
/// let rows = [(3, "north", 8), (1, "north", 5)];
/// let index = build_covering_index(rows, |(id, region, units)| {
///     Ok(((region, id), units))
/// })?;
/// assert_eq!(index.values().copied().collect::<Vec<_>>(), [5, 8]);
/// # Ok::<(), std::io::Error>(())
/// ```
pub fn build_covering_index<R, K: Ord, V>(
    rows: impl IntoIterator<Item = R>,
    mut project: impl FnMut(R) -> io::Result<(K, V)>,
) -> io::Result<BTreeMap<K, V>> {
    let mut index = BTreeMap::new();
    for row in rows {
        let (key, value) = project(row)?;
        match index.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert(value);
            }
            Entry::Occupied(_) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "duplicate covering index key",
                ));
            }
        }
    }
    Ok(index)
}
