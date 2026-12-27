import Generated.Funs
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result

abbrev guarded {P : Type} (p : replica.Perform P) :=
  replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication p

variable {P : Type} (p : replica.Perform P) (s : P)

theorem latchBlocked (l : replica.Latch) (blocked : l ≠ .Clear) (op : replica.Barrier) :
    (guarded p).run ⟨s,l⟩ op = ok (false,⟨s,l⟩) := by
  cases l
  · exact (blocked rfl).elim
  all_goals simp [replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]

theorem latchAck {t : P} {op : replica.Barrier}
    (h : p.perform s op = ok (.Acknowledged,t)) :
    (guarded p).run ⟨s,.Clear⟩ op = ok (true,⟨t,.Clear⟩) := by
  cases op <;> simp [
    replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,h]

theorem latchLost {t : P} (h : p.perform s .Rename = ok (.Lost,t)) :
    (guarded p).run ⟨s,.Clear⟩ .Rename = ok (true,⟨t,.Uncertain⟩) ∧
    (guarded p).run ⟨t,.Uncertain⟩ .SyncParent = ok (false,⟨t,.Uncertain⟩) := by
  refine ⟨?_,latchBlocked p t .Uncertain (by simp) _⟩
  simp [
    replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,h]

theorem latchReject {t : P} {op : replica.Barrier}
    (h : p.perform s op = ok (.Rejected,t)) :
    (guarded p).run ⟨s,.Clear⟩ op = ok (false,⟨t,.Failed⟩) := by
  cases op <;> simp [replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,h]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
