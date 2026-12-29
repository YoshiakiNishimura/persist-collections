import PageRead

namespace PersistCollectionsProofKernel.Maintenance.PageWrite
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open PageRead (word val_word)

/-- Each chunk consists of the bytes actually accepted by Write::write.
    Empty chunks contribute nothing. The magic and trailer are outside it. -/
def update (acc : UInt32) (b : UInt8) : UInt32 :=
  (List.range 8).foldl crcStep (acc ^^^ b.toUInt32)

def stream (acc : UInt32) (chunks : List Bytes) : UInt32 :=
  chunks.foldl (fun state chunk => chunk.foldl update state) acc

theorem stream_flatten (chunks : List Bytes) (acc : UInt32) :
    stream acc chunks = chunks.flatten.foldl update acc := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons,List.foldl_append,← ih]
    rfl

def encoder (chunks : List Bytes) : EncodeOutput Bytes UInt32 Unit where
  magic out := ok (.Ok (),out ++ magic)
  body out := ok (.Ok (stream 0xffffffff chunks ^^^ 0xffffffff),out ++ chunks.flatten)
  trailer out digest := ok (.Ok (),out ++ le32 digest.toNat)

theorem encoding_exact (codec : Codec) (page : DiskPage) (chunks : List Bytes)
    (encoded : chunks.flatten = codec.encode page) :
    encode_checked (encoder chunks) [] = ok (.Ok (),checked codec page) := by
  simp only [encode_checked,encoder,bind_ok,uncurry,stream_flatten,encoded,
    List.nil_append,List.append_assoc]
  rfl

/-- A successful reservation starts immediately after the selected prefix.
    Reuse splits the old file at that offset and retains the unused suffix. -/
def output (payload : Bytes) : FrameOutput Bytes Unit where
  bad_size := ok ()
  reserve prior size :=
    if prior.length + size.val ≤ maxId then ok (.Ok (word prior.length),prior)
    else ok (.Err (),prior)
  header prior offset n := ok (.Ok (),prior.take offset.val ++ le32 n.val)
  payload partialFile := ok (.Ok (),partialFile ++ payload)

def emit (codec : Codec) (prior : Bytes) (p : DiskPage) :
    Result (Option (Bytes × Nat)) := do
  let (encoded,payload) ← encode_checked (encoder [codec.encode p]) []
  match encoded with
  | .Err _ => ok none
  | .Ok _ =>
    if payload.length ≤ maxId then
      let (status,file) ← write_frame (output payload) prior (word payload.length)
      match status with
      | .Err _ => ok none
      | .Ok offset => ok (some (file,offset.val))
    else ok none

theorem size_gate (size : Word) :
    frame_end 4#u64 size core.num.U64.MAX =
      ok (if 0 < size.val ∧ size.val ≤ 16777216 then some (word (4 + size.val)) else none) := by
  rw [PageRead.end_exact]
  have max : core.num.U64.MAX.val = 18446744073709551615 := by
    simp [core.num.U64.MAX,U64.rMax]
  rw [max,show (4#u64).val = 4 from rfl]
  by_cases small : size.val ≤ 16777216
  · simp [small,show 4 + size.val ≤ 18446744073709551615 by omega]
  · simp [small]

theorem emit_exact (codec : Codec) (prior : Bytes) (p : DiskPage) :
    emit codec prior p = ok (
      if (checked codec p).length ≤ 16777216 ∧ prior.length + (frame codec p).length ≤ maxId
      then some (prior ++ frame codec p,prior.length) else none) := by
  have encoded := encoding_exact codec p [codec.encode p] (by simp)
  have pos : 0 < (checked codec p).length := by simp [checked,envelope,magic]
  have size : (frame codec p).length = 4 + (checked codec p).length := by
    unfold frame
    rw [List.length_append]
    rfl
  simp only [emit,encoded,bind_ok,uncurry,size]
  by_cases fits : (checked codec p).length ≤ maxId
  · simp only [fits,↓reduceIte,write_frame,size_gate,val_word fits,pos,true_and,bind_ok]
    by_cases small : (checked codec p).length ≤ 16777216
    · have sz : 4 + (checked codec p).length ≤ 18446744073709551615 := by omega
      by_cases cap : prior.length + (4 + (checked codec p).length) ≤ maxId
      · have start : prior.length ≤ maxId := by omega
        simp only [small,cap,↓reduceIte,output,bind_ok,uncurry,val_word sz,val_word start,
          val_word fits,List.take_length,List.append_assoc,frame,true_and]
      · simp only [small,cap,↓reduceIte,output,bind_ok,uncurry,val_word sz,and_false]
    · simp only [small,↓reduceIte,output,bind_ok,uncurry,false_and]
  · have large : ¬ (checked codec p).length ≤ 16777216 := by unfold maxId at fits; omega
    simp [fits,large]

/-- Logical tree shape is checked separately from the frame writer. -/
def savePage (codec : Codec) (file : Bytes) (first : Nat) (p : DiskPage) :
    Option (Bytes × Link) := do
  if acceptable first p && backwards file.length p then
    let some (out,addr) ← Option.ofResult (emit codec file p) | none
    some (out,(first,addr))
  else none

theorem savePage_eq (codec : Codec) (file : Bytes) (first : Nat) (p : DiskPage) :
    savePage codec file first p = writePage codec file first p := by
  simp only [savePage,emit_exact,Option.ofResult,Result.match.ok,writePage,
    Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | simp_all

/-- Children are emitted before the parent uses their returned offsets. -/
def saveTree (codec : Codec) : Nat → Bytes → Child → Option (Bytes × Link)
  | 0, _, _ => none
  | _ + 1, file, (first,.leaf rows) => savePage codec file first (.leaf rows)
  | n + 1, file, (first,.branch cs) => do
    let (mid,placed) ← writeChildren (saveTree codec n) file cs
    savePage codec mid first (branchRecord placed)

theorem saveTree_eq (codec : Codec) (n : Nat) :
    saveTree codec n = writeTree codec n := by
  induction n with
  | zero => funext file root; rfl
  | succ n ih =>
    funext file root
    rcases root with ⟨first,tree⟩
    cases tree <;> simp only [saveTree,writeTree,ih,savePage_eq]

/-- Observe the extracted reader on the published prefix only. -/
def decodeOne (codec : Codec) (file : Bytes) (addr : Nat) : Option DiskPage :=
  if addr ≤ maxId then
    (Option.ofResult (do
       let r ← read_frame (PageRead.input codec) file (word addr) (word file.length)
       ok (PageRead.resultPage r))).join
  else none

theorem decodeOne_eq (codec : Codec) (file : Bytes) (fits : file.length ≤ maxId)
    (addr : Nat) : decodeOne codec file addr = readFrame codec file addr := by
  unfold decodeOne
  split
  next h =>
    rw [PageRead.decode_exact _ _ _ _ (val_word fits),val_word h]
    simp [Option.ofResult]
  next h =>
    have beyond : file.length ≤ addr := by omega
    simp [readFrame,List.drop_eq_nil_of_le beyond,read32]

def loadTree (codec : Codec) (file : Bytes) : Nat → Link → Option Page
  | 0, _ => none
  | d + 1, link => do
    let p ← decodeOne codec file link.2
    if acceptable link.1 p && backwards link.2 p then
      match p with
      | .leaf rows => some (.leaf rows)
      | .branch links =>
        (links.mapM (fun c => (loadTree codec file d c).map (c.1, ·))).map Page.branch
    else none

theorem loadTree_eq (codec : Codec) (file : Bytes) (fits : file.length ≤ maxId)
    (d : Nat) : loadTree codec file d = read codec file d := by
  induction d with
  | zero => funext l; rfl
  | succ d ih =>
    funext link
    rw [loadTree,decodeOne_eq _ _ fits,ih,Physical.read]
    cases readFrame codec file link.2 with
    | none => rfl
    | some p => cases p <;> simp [Bind.bind,Option.bind]

def reopen (codec : Codec) (file : Bytes) (endPos : Nat) (root : Link) : Option Page :=
  if endPos ≤ file.length ∧ endPos ≤ maxId then
    loadTree codec (file.take endPos) (root.2 + 1) root
  else none

theorem reopen_eq (codec : Codec) (file : Bytes) (endPos : Nat) (root : Link) :
    reopen codec file endPos root = reopenTree codec file endPos root := by
  unfold reopen reopenTree
  split
  next h => rw [loadTree_eq _ _ (by simp; omega)]
  next => rfl

/-- No hypothesis about successful decoding. The caller supplies only the
    result of writing the logical tree. Arbitrary trailing bytes are ignored. -/
theorem save_load (codec : Codec) (fuel : Nat) (prior : Bytes) (root : Child)
    (file : Bytes) (link : Link) (tail : Bytes)
    (saved : saveTree codec fuel prior root = some (file,link)) :
    (∃ suffix, file = prior ++ suffix) ∧ link.1 = root.1 ∧
      reopen codec (file ++ tail) file.length link = some root.2 := by
  rw [saveTree_eq] at saved
  rw [reopen_eq]
  exact writeTree_roundtrip codec fuel prior root file link tail saved

/-- The root can be a new parent over existing children. The bytes after
    the overwritten range survive exactly, even for an interior free gap. -/
def place (codec : Codec) (file : Bytes) (offset first : Nat) (page : DiskPage) :
    Option (Bytes × Link) := do
  if offset ≤ file.length then
    let (written,l) ← savePage codec (file.take offset) first page
    some (written ++ file.drop written.length,l)
  else none

theorem place_spec (codec : Codec) (file : Bytes) (offset first : Nat) (p : DiskPage)
    (saved : place codec file offset first p = some (out,link)) :
    out = splice file offset (frame codec p) ∧ link = (first,offset) ∧
      writePage codec (file.take offset) first p =
        some (file.take offset ++ frame codec p,link) := by
  unfold place at saved
  split at saved
  next inside =>
    rw [savePage_eq] at saved
    unfold writePage at *
    split at saved
    next checks =>
      have len : (file.take offset).length = offset := by simp [inside]
      simp only [Bind.bind,Option.bind,Option.some.injEq,Prod.mk.injEq] at saved
      obtain ⟨rfl,rfl⟩ := saved
      simp only [checks,↓reduceIte]
      simp [splice,len]
    next => contradiction
  next => contradiction

theorem placed_frame (codec : Codec) (file : Bytes) (offset first : Nat) (p : DiskPage)
    (saved : place codec file offset first p = some (out,link)) :
    PageRead.Stored codec out offset p := by
  obtain ⟨layout,_,written⟩ := place_spec codec file offset first p saved
  unfold writePage at written
  split at written
  next checks =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
    have inside : offset ≤ file.length := by
      unfold place at saved
      split at saved
      · assumption
      · contradiction
    refine ⟨checks.1.2,?_⟩
    rw [layout,splice,List.append_assoc]
    have len : (file.take offset).length = offset := by simp [inside]
    rw [List.drop_append_of_le_length (by omega),List.drop_take]
    simp
  next => contradiction

/-- Also recover the exact new stream position, not just the decoded page. -/
theorem placed_read (codec : Codec) (file : Bytes) (offset limit : Word)
    (first : Nat) (p : DiskPage) (len : limit.val = out.length)
    (saved : place codec file offset.val first p = some (out,link)) :
    ∃ rest, read_frame (PageRead.input codec) out offset limit =
      ok (.Ok (p,word (offset.val + (frame codec p).length)),rest) :=
  PageRead.read_stored _ _ _ _ _ len (placed_frame _ _ _ _ _ saved)

theorem shared_branch (codec : Codec) (file : Bytes) (offset first : Nat)
    (xs : List Placed)
    (children : ∀ c ∈ xs, Stored codec (file.take offset) c.1 c.2)
    (saved : place codec file offset first (branchRecord xs) = some (out,link))
    (fits : out.length ≤ maxId) (tail : Bytes) :
    reopen codec (out ++ tail) out.length link = some (branchTree xs) := by
  obtain ⟨layout,_,written⟩ := place_spec _ _ _ _ _ saved
  have stored : Stored codec out link (branchTree xs) := by
    rw [layout]
    exact splice_branch codec file offset first xs children written
  rw [reopen_eq]
  exact reopen_written stored tail fits

theorem reused_leaf (codec : Codec) (file : Bytes) (offset first : Nat)
    (rows : List Row)
    (saved : place codec file offset first (.leaf rows) = some (out,link))
    (fits : out.length ≤ maxId) (tail : Bytes) :
    reopen codec (out ++ tail) out.length link = some (.leaf rows) := by
  obtain ⟨layout,_,written⟩ := place_spec _ _ _ _ _ saved
  have stored : Stored codec out link (.leaf rows) := by
    rw [layout]
    exact splice_leaf codec file offset first rows written
  rw [reopen_eq]
  exact reopen_written stored tail fits

-- Materializing the serialized body as one chunk leaves both the CRC
-- and the complete checked envelope unchanged for any chunk boundaries.
theorem bufferedExact (chunks : List Bytes) (prior : Bytes) :
    encode_checked (encoder [chunks.flatten]) prior =
      encode_checked (encoder chunks) prior := by
  simp only [encode_checked, encoder, bind_ok, uncurry, stream_flatten,
    List.flatten_cons, List.flatten_nil, List.append_nil]

-- A caller may add its own per-frame header between checked bodies.
def batch (pack : List Bytes → List Bytes) (header : Bytes → Bytes) :
    List (List Bytes) → Bytes → Result Bytes
  | [], prior => ok prior
  | chunks :: rest, prior => do
    let (_, out) ← encode_checked (encoder (pack chunks)) (header prior)
    batch pack header rest out

theorem batchExact (header : Bytes → Bytes) (frames : List (List Bytes)) (prior : Bytes) :
    batch (fun cs => [cs.flatten]) header frames prior =
      batch id header frames prior := by
  induction frames generalizing prior with
  | nil => rfl
  | cons chunks rest ih =>
    simp only [batch, bufferedExact, id_eq, ih]

-- A saturated estimate can request only the missing part of the
-- retention budget. The allocator itself can round the capacity up.
theorem reserveBound (len capacity hint maxWord : Nat)
    (fits : len ≤ capacity) (room : 524288 ≤ maxWord)
    (grow : capacity < min (min ((len + 8) * hint) maxWord) 524288) :
    let target := min (min ((len + 8) * hint) maxWord) 524288
    target = min ((len + 8) * hint) 524288 ∧
      0 < target - len ∧ len + (target - len) ≤ 524288 := by
  dsimp
  omega

end PersistCollectionsProofKernel.Maintenance.PageWrite
