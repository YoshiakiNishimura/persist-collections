//! The production migration driver. Platform operations are supplied by the
//! managed store. Only the directory barrier can fail after publication.
#[derive(Clone, Copy)]
pub enum Command {
    Copy,
    Verify,
    Sync,
    Publish,
    Confirm,
    Cleanup,
}

pub enum Outcome {
    Aborted,
    Uncertain,
    Installed,
}

pub trait Effects {
    fn perform(&mut self, command: Command) -> bool;
}

pub fn run<E: Effects>(io: &mut E) -> Outcome {
    if !io.perform(Command::Copy) {
        return Outcome::Aborted;
    }
    if !io.perform(Command::Verify) {
        return Outcome::Aborted;
    }
    if !io.perform(Command::Sync) {
        return Outcome::Aborted;
    }
    if !io.perform(Command::Publish) {
        return Outcome::Aborted;
    }
    if !io.perform(Command::Confirm) {
        return Outcome::Uncertain;
    }
    // Cleanup is best effort. Its failure cannot undo the durable selector.
    io.perform(Command::Cleanup);
    Outcome::Installed
}

/// Each next call consumes one record or reports end of input.
pub trait Rows {
    type Text;
    fn next_row(&mut self) -> Option<(u64, Self::Text)>;
    fn equal(a: Self::Text, b: Self::Text) -> bool;
}

pub fn matches<R: Rows>(cursor: u64, other: u64, mut src: R, mut dst: R) -> bool {
    if cursor != other {
        return false;
    }
    loop {
        match (src.next_row(), dst.next_row()) {
            (None, None) => return true,
            (Some((i, a)), Some((j, b))) => {
                if i != j || !R::equal(a, b) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}
