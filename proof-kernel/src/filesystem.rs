//! Production filesystem ordering. Each primitive returns true only on
//! completion. No failed barrier is retried in this transaction.
use crate::migration::{Command, Effects};

#[derive(Clone, Copy)]
pub enum Op {
    WriteImage,
    VerifyImage,
    SyncFiles,
    SyncImage,
    SyncParent,
    WriteTemp,
    SyncTemp,
    Rename,
    SyncRoot,
    Activate,
    Remove,
    SyncRemoval,
}

pub trait Files {
    fn execute(&mut self, op: Op) -> bool;
}

impl<T: Files> Effects for T {
    fn perform(&mut self, command: Command) -> bool {
        use Op::*;
        match command {
            Command::Copy => self.execute(WriteImage),
            Command::Verify => self.execute(VerifyImage),
            Command::Sync => {
                self.execute(SyncFiles)
                    && self.execute(SyncImage)
                    && self.execute(SyncParent)
                    && self.execute(WriteTemp)
                    && self.execute(SyncTemp)
            }
            Command::Publish => self.execute(Rename),
            Command::Confirm => self.execute(SyncRoot),
            Command::Cleanup => {
                self.execute(Activate) && self.execute(Remove) && self.execute(SyncRemoval)
            }
        }
    }
}

/// The caller supplies directory metadata and exact name comparisons.
pub fn retire(directory: bool, owned: bool, active: bool) -> bool {
    directory && owned && !active
}
