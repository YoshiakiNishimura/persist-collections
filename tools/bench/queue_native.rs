#[path = "examples/five/clients.rs"]
mod clients;
use std::ffi::c_void;

// C++ keeps owner alive on this thread. No pointer is stored or sent to clients.
// Return to the caller only on failure. A successful run parks for SIGKILL.
#[unsafe(no_mangle)]
pub extern "C" fn queue_run(
    owner: *mut c_void,
    put: extern "C" fn(*mut c_void, usize, usize) -> bool,
    len: usize,
    c: usize,
    b: usize,
) {
    let _ = std::panic::catch_unwind(|| {
        clients::clients_run(|i, j| Ok(put(owner, i, j)), len, c, b).unwrap()
    });
}
