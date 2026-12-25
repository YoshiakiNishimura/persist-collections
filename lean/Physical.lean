import CowRecovery

namespace PersistCollections.BPlusTree.Cow.Physical

abbrev Bytes := List UInt8

/-- The selected page codec consumes its whole input on a successful round trip. -/
structure Codec where
  encode : DiskPage → Bytes
  decode : Bytes → Option DiskPage
  roundtrip : ∀ p, decode (encode p) = some p

def le32 (n : Nat) : Bytes :=
  [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536),
    UInt8.ofNat (n / 16777216)]

def read32 : Bytes → Option (Nat × Bytes)
  | a :: b :: c :: d :: rest =>
    some (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat, rest)
  | _ => none

theorem read32_write (n : Nat) (rest : Bytes) (fits : n < 4294967296) :
    read32 (le32 n ++ rest) = some (n, rest) := by
  simp [le32, read32, UInt8.toNat_ofNat]
  omega

def magic : Bytes := [80, 67, 83, 67, 1]

def crcStep (word : UInt32) (_ : Nat) : UInt32 :=
  if word &&& 1 == 1 then (word >>> 1) ^^^ 0xedb88320 else word >>> 1

def crc32 (bytes : Bytes) : UInt32 :=
  let step (acc : UInt32) (b : UInt8) :=
    (List.range 8).foldl crcStep (acc ^^^ b.toUInt32)
  (bytes.foldl step 0xffffffff) ^^^ 0xffffffff

def envelope (body : Bytes) : Bytes :=
  magic ++ (body ++ le32 (crc32 body).toNat)

def checked (codec : Codec) (page : DiskPage) : Bytes :=
  envelope (codec.encode page)

def uncheck (codec : Codec) (payload : Bytes) : Option DiskPage :=
  let remaining := payload.drop magic.length
  let n := remaining.length - 4
  let body := remaining.take n
  if payload.take magic.length = magic ∧ remaining.drop n = le32 (crc32 body).toNat then
    codec.decode body
  else none

theorem checked_roundtrip (codec : Codec) (page : DiskPage) :
    uncheck codec (checked codec page) = some page := by
  have size (n : Nat) : (le32 n).length = 4 := rfl
  simp [uncheck, checked, envelope, size, codec.roundtrip]

def frame (codec : Codec) (p : DiskPage) : Bytes :=
  let payload := checked codec p
  le32 payload.length ++ payload

def readFrame (codec : Codec) (file : Bytes) (offset : Nat) : Option DiskPage := do
  let (size, suffix) ← read32 (file.drop offset)
  if 0 < size ∧ size ≤ 16777216 ∧ size ≤ suffix.length then
    uncheck codec (suffix.take size)
  else none

theorem frame_local (codec : Codec) (p : DiskPage) (prior tail : Bytes)
    (fits : (checked codec p).length ≤ 16777216) :
    readFrame codec (prior ++ (frame codec p ++ tail)) prior.length = some p := by
  have positive : 0 < (checked codec p).length := by
    simp [checked, envelope, magic]
  unfold readFrame frame
  rw [List.drop_left]
  simp only [List.append_assoc, read32_write _ _ (by omega : (checked codec p).length < 4294967296)]
  simp [Bind.bind, Option.bind, positive, fits, checked_roundtrip]

def acceptable (first : Nat) (p : DiskPage) : Bool :=
  let keys := match p with
    | .leaf rows => rows.map Row.id
    | .branch links => links.map Prod.fst
  decide (keys.head? = some first ∧ keys.length ≤ 16 ∧ keys.Pairwise (· < ·))

def backwards (offset : Nat) : DiskPage → Bool
  | .leaf _ => true
  | .branch links => links.all (fun link => decide (link.2 < offset))

def writePage (codec : Codec) (file : Bytes) (first : Nat) (p : DiskPage) :
    Option (Bytes × Link) :=
  if acceptable first p && backwards file.length p &&
      decide ((checked codec p).length ≤ 16777216) &&
      decide (file.length + (frame codec p).length ≤ maxId) then
    some (file ++ frame codec p, (first, file.length))
  else none

def read (codec : Codec) (file : Bytes) : Nat → Link → Option Page
  | 0, _ => none
  | d + 1, link => do
    let p ← readFrame codec file link.2
    if acceptable link.1 p && backwards link.2 p then
      match p with
      | .leaf rows => some (.leaf rows)
      | .branch links =>
        (links.mapM (fun child => (read codec file d child).map (child.1, ·))).map Page.branch
    else none

abbrev Placed := Link × Page

def branchRecord (xs : List Placed) := DiskPage.branch (xs.map Prod.fst)
def branchTree (xs : List Placed) := Page.branch (xs.map (fun c => (c.1.1, c.2)))

/-- A bottom-up write derivation. Siblings may share earlier records.
    The suffix includes all writes since the record was appended. -/
inductive Stored (codec : Codec) : Bytes → Link → Page → Prop where
  | leaf (prior written tail : Bytes) (first : Nat) (rows : List Row)
      (ok : writePage codec prior first (.leaf rows) = some (written, link)) :
      Stored codec (written ++ tail) link (.leaf rows)
  | branch (prior written tail : Bytes) (first : Nat) (xs : List Placed)
      (children : ∀ c ∈ xs, Stored codec prior c.1 c.2)
      (ok : writePage codec prior first (branchRecord xs) = some (written, link)) :
      Stored codec (written ++ tail) link (branchTree xs)

private theorem page_written (codec : Codec) (prior written tail : Bytes)
    (first : Nat) (p : DiskPage) (ok : writePage codec prior first p = some (written, link)) :
    link.2 = prior.length ∧ written = prior ++ frame codec p ∧
    readFrame codec (written ++ tail) link.2 = some p ∧
    (acceptable link.1 p && backwards link.2 p) = true := by
  unfold writePage at ok
  split at ok
  next checks =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
    cases ok
    exact ⟨rfl, rfl, by rw [List.append_assoc]; exact frame_local codec p prior tail checks.1.2,
      by simp only [Bool.and_eq_true]; exact checks.1.1⟩
  next => contradiction

private theorem read_children (codec : Codec) (file : Bytes) (d : Nat) (xs : List Placed)
    (ok : ∀ c ∈ xs, read codec file d c.1 = some c.2) :
    ((xs.map Prod.fst).mapM (fun child => (read codec file d child).map (child.1, ·))) =
      some (xs.map (fun c => (c.1.1, c.2))) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.map_cons, List.mapM_cons, ok c (by simp),
      ih (fun x hx => ok x (List.mem_cons_of_mem c hx))]
    rfl

theorem tree_roundtrip (stored : Stored codec file link tree) (tail : Bytes)
    (fuel : Nat) (enough : link.2 < fuel) :
    read codec (file ++ tail) fuel link = some tree := by
  induction stored generalizing tail fuel with
  | leaf prior written suffix first rows ok =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ d =>
      obtain ⟨_, _, hit, checks⟩ := page_written codec prior written (suffix ++ tail) first _ ok
      rw [List.append_assoc, read, hit]
      simp [Bind.bind, Option.bind, checks]
  | branch prior written suffix first xs children ok ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ d =>
      obtain ⟨_, layout, hit, checks⟩ := page_written codec prior written (suffix ++ tail) first _ ok
      have both := checks
      simp only [Bool.and_eq_true] at both
      have back := both.2
      unfold branchRecord backwards at back
      have allChildren := read_children codec (written ++ (suffix ++ tail)) d xs (by
        intro c hc
        have smaller := List.all_eq_true.mp back c.1 (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simp only [decide_eq_true_eq] at smaller
        rw [layout, List.append_assoc]
        exact ih c hc _ d (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ enough)))
      rw [List.append_assoc, read, hit]
      unfold branchRecord at checks
      simp only [Bind.bind, Option.bind, checks, if_true, branchRecord, allChildren]
      rfl

/-- The caller supplies the root offset and the published byte boundary. -/
def reopenTree (codec : Codec) (file : Bytes) (endPos : Nat) (root : Link) : Option Page :=
  if endPos ≤ file.length ∧ endPos ≤ maxId then
    read codec (file.take endPos) (root.2 + 1) root
  else none

theorem reopen_written (stored : Stored codec file link tree) (tail : Bytes)
    (fits : file.length ≤ maxId) :
    reopenTree codec (file ++ tail) file.length link = some tree := by
  simpa [reopenTree, fits] using tree_roundtrip stored [] (link.2 + 1) (Nat.lt_succ_self _)

theorem Stored.append (h : Stored codec file link tree) (tail : Bytes) :
    Stored codec (file ++ tail) link tree := by
  cases h with
  | leaf prior written suffix first rows ok =>
    rw [List.append_assoc]
    exact .leaf prior written _ first rows ok
  | branch prior written suffix first xs children ok =>
    rw [List.append_assoc]
    exact .branch prior written _ first xs children ok

def writeChildren (write : Bytes → Child → Option (Bytes × Link)) :
    Bytes → List Child → Option (Bytes × List Placed)
  | file, [] => some (file, [])
  | file, c :: cs => do
    let (mid, link) ← write file c
    let (out, rest) ← writeChildren write mid cs
    some (out, (link, c.2) :: rest)

def writeTree (codec : Codec) : Nat → Bytes → Child → Option (Bytes × Link)
  | 0, _, _ => none
  | _ + 1, file, (first, .leaf rows) => writePage codec file first (.leaf rows)
  | d + 1, file, (first, .branch children) => do
    let (mid, placed) ← writeChildren (writeTree codec d) file children
    writePage codec mid first (branchRecord placed)

private def Written (codec : Codec) (file : Bytes) (c : Child) (out : Bytes) (link : Link) :=
  (∃ suffix, out = file ++ suffix) ∧ link.1 = c.1 ∧ out.length ≤ maxId ∧ Stored codec out link c.2

private theorem children_written (codec : Codec) (write : Bytes → Child → Option (Bytes × Link))
    (spec : ∀ file c out link, write file c = some (out, link) → Written codec file c out link)
    (cs : List Child) (file out : Bytes) (placed : List Placed)
    (ok : writeChildren write file cs = some (out, placed)) :
    (∃ suffix, out = file ++ suffix) ∧ branchTree placed = .branch cs ∧
      ∀ p ∈ placed, Stored codec out p.1 p.2 := by
  induction cs generalizing file out placed with
  | nil =>
    cases ok
    exact ⟨⟨[], by simp⟩, rfl, by simp⟩
  | cons c cs ih =>
    cases h : write file c with
    | none => simp [writeChildren, h] at ok
    | some pair =>
      obtain ⟨mid, link⟩ := pair
      cases rest : writeChildren write mid cs with
      | none => simp [writeChildren, h, rest] at ok
      | some pair =>
        obtain ⟨last, xs⟩ := pair
        simp [writeChildren, h, rest] at ok
        obtain ⟨rfl, rfl⟩ := ok
        obtain ⟨⟨a, ha⟩, fence, _, stored⟩ := spec file c mid link h
        obtain ⟨⟨b, hb⟩, shape, all⟩ := ih mid _ xs rest
        refine ⟨⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩, ?_, ?_⟩
        · simp only [branchTree, Page.branch.injEq] at shape
          simp [branchTree, shape, fence]
        · intro p member
          rcases List.mem_cons.mp member with eq | later
          · subst p
            rw [hb]
            exact stored.append b
          · exact all p later

private theorem write_spec (codec : Codec) (d : Nat) (file : Bytes) (c : Child)
    (out : Bytes) (link : Link) (ok : writeTree codec d file c = some (out, link)) :
    Written codec file c out link := by
  induction d generalizing file c out link with
  | zero => contradiction
  | succ d ih =>
    rcases c with ⟨first, page⟩
    cases page with
    | leaf rows =>
      have stored := Stored.leaf (codec := codec) (link := link) file out [] first rows ok
      simp only [List.append_nil] at stored
      simp only [writeTree, writePage] at ok
      split at ok
      next checks =>
        cases ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
        exact ⟨⟨_, rfl⟩, rfl, by rw [List.length_append]; exact checks.2, stored⟩
      next => contradiction
    | branch cs =>
      cases h : writeChildren (writeTree codec d) file cs with
      | none => simp [writeTree, h] at ok
      | some pair =>
        obtain ⟨mid, xs⟩ := pair
        simp [writeTree, h] at ok
        obtain ⟨⟨suffix, layout⟩, shape, children⟩ :=
          children_written codec _ ih cs file mid xs h
        have stored := Stored.branch mid out [] first xs children ok
        rw [List.append_nil, shape] at stored
        unfold writePage at ok
        split at ok
        next checks =>
          cases ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
          refine ⟨⟨suffix ++ frame codec (branchRecord xs), ?_⟩, rfl, ?_, stored⟩
          · rw [layout, List.append_assoc]
          · rw [List.length_append]; exact checks.2
        next => contradiction

theorem writeTree_roundtrip (codec : Codec) (d : Nat) (prior : Bytes) (root : Child)
    (file : Bytes) (link : Link) (tail : Bytes)
    (ok : writeTree codec d prior root = some (file, link)) :
    (∃ suffix, file = prior ++ suffix) ∧ link.1 = root.1 ∧
      reopenTree codec (file ++ tail) file.length link = some root.2 := by
  obtain ⟨extendsFile, fence, fits, stored⟩ := write_spec codec d prior root file link ok
  exact ⟨extendsFile, fence, reopen_written stored tail fits⟩

-- Rust CLI fixture from the first JSON insert into an empty COW store.
example :
    let payload := envelope "{\"Leaf\":[[1,\"first\"]]}".toUTF8.data.toList
    le32 payload.length ++ payload =
      [31, 0, 0, 0, 80, 67, 83, 67, 1, 123, 34, 76, 101, 97, 102, 34, 58, 91,
       91, 49, 44, 34, 102, 105, 114, 115, 116, 34, 93, 93, 125, 115, 240, 109, 127] := by
  native_decide

end PersistCollections.BPlusTree.Cow.Physical
