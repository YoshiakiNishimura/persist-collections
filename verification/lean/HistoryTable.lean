import HistoryChecksum
import HistoryWords

namespace PersistCollectionsProofKernel.HistoryTable
open HistoryChecksum (W bit reference fast checksum table)
open HistoryWords (Small)

def rounds (f : W → W) : Nat → W → W
  | 0, x => x
  | n+1, x => rounds f n (f x)

theorem eight (f : W → W) (x : W) : rounds f 8 x = HistoryChecksum.iter f x := by rfl

-- Functional view of writes to the initially zero-filled table.
def fill : Nat → Nat → W
  | 0, _ => 0
  | n+1, i => if i = n then rounds bit 8 (BitVec.ofNat 32 n) else fill n i

theorem initialized (n i : Nat) (lt : i < n) :
    fill n i = rounds bit 8 (BitVec.ofNat 32 i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fill]
    split
    next eq => rw [eq]
    next ne => exact ih (by omega)

def index (x : W) (b : UInt8) := (x.extractLsb' 0 8) ^^^ b.toBitVec

theorem lookup (i : BitVec 8) : fill 256 i.toNat = table i := by
  rw [initialized _ _ i.isLt,eight]
  have widen : BitVec.ofNat 32 i.toNat = i.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [widen]; rfl

theorem slot (x : W) (b : UInt8) :
    index x b = (x ^^^ b.toBitVec.zeroExtend 32).extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i < 32 := by omega
  simp [index,hi,h]

def update (x : W) (b : UInt8) := (x >>> 8) ^^^ fill 256 (index x b).toNat

theorem same : update = fast := by
  funext x b
  rw [update,slot,lookup]
  rfl

def crc (bs : List UInt8) : Small := ⟨checksum update bs⟩

theorem compatible (bs : List UInt8) : crc bs = (⟨checksum reference bs⟩ : Small) := by
  rw [crc,same,HistoryChecksum.compatible]

def previous (bs : List UInt8) : Small := ⟨checksum reference bs⟩

theorem read_old {arenas pin root bs}
    (placed : HistoryFooter.Placed
      (HistoryHeader.layout HistoryWords.fields (HistoryWords.format previous) arenas)
      pin root bs) :
    HistoryLinks.walk (HistoryWords.fetch crc arenas) pin.generation root =
      some (pin,(HistoryChain.bases bs pin).reverse) := by
  have eq : crc = previous := funext compatible
  rw [eq]
  exact HistoryWords.walk placed

end PersistCollectionsProofKernel.HistoryTable
