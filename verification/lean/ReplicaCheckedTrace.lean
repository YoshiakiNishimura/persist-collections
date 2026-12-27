import ReplicaWholeTrace
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline
open ReplicaDecimal
open MigrationCTL.Phase

def WholeState.Fits (s : WholeState) :=
  ∀ i, i < (width s.current.2.1).val →
    (asItems s.disk (s.base+i)).map (fun v => v.val) = s.disk (s.base+i)

def WholeRound.Checked {s} (a : WholeRound s) :=
  ∃ limit other, a.other = checkedStage a.pre.len a.body.len limit other

theorem WholeRound.fits {s} (a : WholeRound s) (check : a.Checked)
    (valid : s.Valid) (fits : s.Fits) : a.finish.Fits := by
  cases seen : a.advanced with
  | true =>
    obtain ⟨_,_,_,_,visibility⟩ := a.recorded
    have accepted : a.outcome ≠ .Rejected := by
      intro bad
      simp [bad,firstVisible,seen] at visibility
    obtain ⟨limit,other,eq⟩ := check
    have run := a.run
    rw [eq] at run
    rw [finish,ite_eq_left seen]
    exact fun _ hi => checkedStageBytes a.enc run accepted hi
  | false =>
    rw [finish,ite_eq_right (by simp [seen])]
    intro i hi
    change (asItems a.disk (s.base+i)).map _ = a.disk (s.base+i)
    have frame := publicationFrame a.run _ (WholeHead.occupied valid i hi)
    simpa only [asItems,frame] using fits i hi

def readSample (s : WholeState) (fits : s.Fits)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :
    Observation s.disk s.base s.current.2.1 where
  fs := damagedStage s.disk (maximumDamage s.base s.current.2.1) junk
  fault := fault
  healthy := fun i hi _ => fits i hi
  budget := by
    have count := stageDamageCount s.disk s.base s.current.2.1 junk
    omega

inductive CheckedTrace (start : WholeState) : List Bool → WholeState → Prop where
  | nil : CheckedTrace start [] start
  | step {xs s} (prior : CheckedTrace start xs s) (a : WholeRound s) (check : a.Checked) :
      CheckedTrace start (a.advanced :: xs) a.finish
  | exhausted {xs s} (prior : CheckedTrace start xs s)
      (blocked : cachedNext s.current false = none) : CheckedTrace start (false :: xs) s

theorem checkedInvariant {start xs s} (init : WholeState.Valid start) (fits : start.Fits)
    (trace : CheckedTrace start xs s) :
    WholeTrace start xs s ∧ s.Fits := by
  induction trace with
  | nil => exact ⟨.nil,fits⟩
  | step _ a check ih =>
    exact ⟨.step ih.1 a,a.fits check (traceInvariant init ih.1).1 ih.2⟩
  | exhausted _ blocked ih => exact ⟨.exhausted ih.1 blocked,ih.2⟩

theorem checkedRead {start xs s} (init : WholeState.Valid start) (fits : start.Fits)
    (trace : CheckedTrace start xs s) (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :
    openWhole (baseline s.entries []) (bootRows s.disk s.base s.current.2.1 junk fault) s.digest =
      ok (some (s.current,raw s.body.val)) := by
  obtain ⟨plain,bound⟩ := checkedInvariant init fits trace
  exact traceReadable init plain (readSample s bound junk fault) [] (.refl _)

def firstWholeState (five : Bool) (disk : DiskBytes) (base : Nat)
    (f : PairDigest) (pre body : Buffer) : WholeState :=
  ⟨1,[firstGen five .whole],firstGen five .whole,disk,base,f,pre,body⟩

theorem checkedSeed {five disk base f pre body a attempt limit other}
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) freshStage five = ok (.Published,disk)) :
    let s := firstWholeState five disk base f pre body
    s.Valid ∧ s.Fits := by
  exact ⟨headFromSequence (firstCache five .whole) (by intro y hy; exact congrArg (fun z : Gen => z.2.1) (List.mem_singleton.mp hy)) rfl named enc
    (publishSequence run (by simp)).1,fun _ hi => checkedStageBytes enc run (by simp) hi⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
