//! Complete one buffer before the caller may advance to a file barrier.
pub enum Attempt {
    Written(usize),
    Interrupted,
    Error,
}

pub trait Sink {
    fn attempt(&mut self, bytes: &[u8]) -> Attempt;
}

pub fn complete<S: Sink>(sink: &mut S, mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        match sink.attempt(bytes) {
            Attempt::Written(n) => {
                if n == 0 || n > bytes.len() {
                    return false;
                }
                bytes = &bytes[n..];
            }
            Attempt::Interrupted => {}
            Attempt::Error => return false,
        }
    }
    true
}
