import Collections

namespace PersistCollectionsProofKernel.Maintenance.PageRead
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

def word (n : Nat) : Word :=
  U64.ofNatCore (n % 18446744073709551616) (Nat.mod_lt _ (by decide))

theorem val_word {n : Nat} (h : n ≤ 18446744073709551615) : (word n).val = n := by
  unfold word
  rw [U64.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]

@[simp] theorem word_val (x : Word) : word x.val = x :=
  UScalar.eq_of_val_eq (val_word (U64.le_max x))

/-- Includes both arithmetic overflow and out-of-manifest reads. -/
theorem end_exact (a n limit : Word) :
    frame_end a n limit =
      ok (if 0 < n.val ∧ n.val ≤ 16777216 ∧ a.val + n.val ≤ limit.val
          then some (word (a.val + n.val)) else none) := by
  unfold frame_end
  split
  next h => subst n; simp
  next h =>
    have positive : 0 < n.val := Nat.pos_of_ne_zero (fun eq => h (UScalar.eq_of_val_eq eq))
    split
    next large =>
      change n.val > 16777216 at large
      simp [Nat.not_le.mpr large]
    next small =>
      change ¬ n.val > 16777216 at small
      have spec := U64.checked_add_bv_spec a n
      have cap := U64.le_max limit
      cases eq : U64.checked_add a n with
      | none =>
        rw [eq,U64.max_eq] at spec
        change 18446744073709551615 < a.val + n.val at spec
        have overflow : ¬ a.val + n.val ≤ limit.val := by omega
        simp [lift,overflow]
      | some endPos =>
        rw [eq] at spec
        have value : endPos.val = a.val + n.val := spec.2.1
        simp only [lift,bind_ok]
        change (if endPos.val ≤ limit.val then ok (some endPos) else ok none) = _
        rw [← value,word_val]
        simp [positive,Nat.le_of_not_gt small]
        split <;> rfl

/-- Checked<F>::decode in byte operations. The codec abstraction handles
    complete consumption of the body. A short checksum trailer is an error. -/
def decodeEnvelope (codec : Codec) (payload : Bytes) : Option DiskPage :=
  if payload.take 5 = magic then
    let rest := payload.drop 5
    if rest.length < 4 then none else
      let body := rest.take (rest.length - 4)
      if rest.drop (rest.length - 4) = le32 (crc32 body).toNat then codec.decode body
      else none
  else none

theorem envelope_exact (codec : Codec) (payload : Bytes) :
    decodeEnvelope codec payload = uncheck codec payload := by
  unfold decodeEnvelope uncheck
  rw [show magic.length = 5 from rfl]
  by_cases short : (payload.drop 5).length < 4
  · have bad (n : Nat) : (payload.drop 5).drop ((payload.drop 5).length - 4) ≠ le32 n := by
      intro eq
      have bound := congrArg List.length eq
      rw [List.length_drop,show (le32 n).length = 4 from rfl] at bound
      omega
    simp only [short,bad,↓reduceIte,and_false,ite_self]
  · by_cases h : payload.take 5 = magic <;> simp only [short,h,↓reduceIte,true_and,false_and]

inductive Fault where
  | header | length | payload | invalidPage | duplicate

theorem bad_checksum {B V E : Type} {e : E} (d : DecodeBody B V E) (b : B)
    (error : d.mismatch = ok e) : decode_body d b false = ok (.Err e) := by
  simp [decode_body,error]

theorem trailing_bytes {B V E : Type} {e : E} {value : V} (d : DecodeBody B V E) (b : B)
    (extra : d.parse b = ok (.Ok (value,false))) (error : d.trailing = ok e) :
    decode_body d b true = ok (.Err e) := by
  simp [decode_body,extra,error]

/-- The model codec returns a value only on complete consumption. A partial
    parse and a parser error both project to rejection. -/
def parser (codec : Codec) : DecodeBody Bytes DiskPage Fault where
  mismatch := ok .payload
  trailing := ok .payload
  parse b := match codec.decode b with
    | some p => ok (.Ok (p,true))
    | none => ok (.Err .payload)

def decodeChecked (codec : Codec) (payload : Bytes) :
    Result (core.result.Result DiskPage Fault) :=
  if payload.take 5 = magic then
    let rest := payload.drop 5
    if rest.length < 4 then ok (.Err .payload) else
      let body := rest.take (rest.length - 4)
      decode_body (parser codec) body (decide (rest.drop (rest.length - 4) = le32 (crc32 body).toNat))
  else ok (.Err .payload)

theorem checked_exact (codec : Codec) (payload : Bytes) :
    decodeChecked codec payload = ok (match uncheck codec payload with
      | none => .Err .payload
      | some p => .Ok p) := by
  rw [← envelope_exact]
  unfold decodeChecked decodeEnvelope
  split
  · dsimp only
    split
    · rfl
    · let rest := payload.drop 5
      let body := rest.take (rest.length - 4)
      by_cases h : rest.drop (rest.length - 4) = le32 (crc32 body).toNat
      · dsimp only [body,rest] at h
        cases eq : codec.decode body <;> dsimp only [body,rest] at eq <;>
          simp only [decode_body,parser,h,eq,decide_true,↓reduceIte,bind_ok,uncurry]
      · dsimp only [body,rest] at h
        simp only [decode_body,parser,h,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
  · rfl

/-- The input state here is the unread suffix. Each call starts with the
    entire published image because the Rust header callback seeks first. -/
def input (codec : Codec) : FrameInput Bytes DiskPage Fault where
  bad_header := ok .header
  bad_length := ok .length
  header file addr := match read32 (file.drop addr.val) with
    | none => ok (.Err .header, file)
    | some (n,rest) => ok (.Ok (word n),rest)
  decode rest n :=
    if n.val ≤ rest.length then
      do
        let result ← decodeChecked codec (rest.take n.val)
        ok (result,rest.drop n.val)
    else ok (.Err .payload,rest)

/-- Input data, independent of a successful Rust read or traversal. -/
structure Stored (codec : Codec) (file : Bytes) (addr : Nat) (p : DiskPage) : Prop where
  fits : (checked codec p).length ≤ 16777216
  bytes : (file.drop addr).take (frame codec p).length = frame codec p

theorem Stored.bound (raw : Stored codec file addr p) :
    addr + (frame codec p).length ≤ file.length := by
  have h := congrArg List.length raw.bytes
  rw [List.length_take,List.length_drop] at h
  have pos : 0 < (frame codec p).length := by simp [frame,le32]
  omega

theorem read_stored (codec : Codec) (file : Bytes) (a limit : Word) (p : DiskPage)
    (len : limit.val = file.length) (raw : Stored codec file a.val p) :
    ∃ tail, read_frame (input codec) file a limit =
      ok (.Ok (p,word (a.val + (frame codec p).length)),tail) := by
  let n := (checked codec p).length
  have fits : n ≤ 16777216 := raw.fits
  have positive : 0 < n := by simp [n,checked,envelope,magic]
  have bound := raw.bound
  have size : (frame codec p).length = 4 + n := by
    unfold frame
    rw [List.length_append]
    rfl
  rw [size] at bound
  have cap := U64.le_max limit
  have header : frame_end a 4#u64 limit = ok (some (word (a.val + 4))) := by
    rw [end_exact]
    change ok (if 0 < (4:Nat) ∧ 4 ≤ 16777216 ∧ a.val + 4 ≤ limit.val then _ else _) = _
    rw [ite_eq_left (by omega)]
    rfl
  have payload : frame_end (word (a.val + 4)) (word n) limit =
      ok (some (word (a.val + (frame codec p).length))) := by
    rw [end_exact,val_word (by omega : a.val + 4 ≤ _),val_word (by omega : n ≤ _),
        size, Nat.add_assoc, ite_eq_left (by omega)]
  let tail := (file.drop a.val).drop (frame codec p).length
  have parts : file.drop a.val = le32 n ++ (checked codec p ++ tail) := by
    have h := List.take_append_drop (frame codec p).length (file.drop a.val)
    rw [raw.bytes] at h
    exact h.symm.trans (List.append_assoc _ _ _)
  have headRead : (input codec).header file a = ok (.Ok (word n),checked codec p ++ tail) := by
    simp only [input,parts,read32_write n _ (by omega)]
  have bodyRead : (input codec).decode (checked codec p ++ tail) (word n) = ok (.Ok p,tail) := by
    simp [input,val_word (by omega : n ≤ 18446744073709551615),n,checked_exact,checked_roundtrip]
  exact ⟨tail,by simp only [read_frame,header,headRead,payload,bodyRead,bind_ok,uncurry]⟩

def resultPage (r : core.result.Result (DiskPage × Word) Fault × Bytes) : Option DiskPage :=
  match r.1 with
  | .Ok (p,_) => some p
  | .Err _ => none

/-- For arbitrary bytes, success and rejection agree with the independent
    byte model. In particular a bad envelope cannot yield a decoded page. -/
theorem decode_exact (codec : Codec) (file : Bytes) (a limit : Word)
    (len : limit.val = file.length) :
    (do let r ← read_frame (input codec) file a limit; ok (resultPage r)) =
      ok (readFrame codec file a.val) := by
  have cap := U64.le_max limit
  have avail := List.length_drop (i := a.val) (l := file)
  unfold read_frame readFrame
  rw [end_exact]
  simp only [show (4#u64).val = 4 from rfl,show 0 < (4:Nat) by decide,
    show (4:Nat) ≤ 16777216 by decide,true_and,bind_ok]
  by_cases header : a.val + 4 ≤ limit.val
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h header))]
    have parsed : ∃ n rest, read32 (file.drop a.val) = some (n,rest) ∧
        n ≤ 4294967295 ∧ a.val + 4 + rest.length = limit.val := by
      generalize file.drop a.val = bs at *
      match bs with
      | x :: y :: z :: w :: rest =>
        refine ⟨_,_,rfl,?_,?_⟩
        · have := x.toNat_lt
          have := y.toNat_lt
          have := z.toNat_lt
          have := w.toNat_lt
          omega
        · simp only [List.length_cons] at avail; omega
      | [] | [_] | [_,_] | [_,_,_] => simp at avail; omega
    obtain ⟨n,rest,parsed,small,count⟩ := parsed
    have nv := val_word (by omega : n ≤ 18446744073709551615)
    have bv := val_word (by omega : a.val + 4 ≤ 18446744073709551615)
    have hread : (input codec).header file a = ok (.Ok (word n),rest) := by
      simp only [input,parsed]
    simp only [hread,parsed,bind_ok,uncurry,end_exact,nv,bv,Option.bind,Bind.bind]
    simp only [show a.val + 4 + n ≤ limit.val ↔ n ≤ rest.length by omega]
    by_cases good : 0 < n ∧ n ≤ 16777216 ∧ n ≤ rest.length
    · simp only [input,good,nv,↓reduceIte,checked_exact,bind_ok]
      cases uncheck codec (rest.take n) <;> simp [resultPage]
    · simp [good,input,resultPage]
  · have short : read32 (file.drop a.val) = none := by
      generalize file.drop a.val = bs at *
      match bs with
      | [] | [_] | [_,_] | [_,_,_] => rfl
      | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at avail; omega
    simp [short,header,input,resultPage]

def rowLoop (next last : Word) : List Nat → Result (Option Word)
  | [] => ok (some last)
  | id :: ids => do
    let good ← valid_row last (word id) next
    if good then rowLoop next (word id) ids else ok none

theorem checked_rows (ids : List Nat) (next last : Word)
    (valid : Outer.checkIds next.val last.val ids = some n) :
    ∃ final, rowLoop next last ids = ok (some final) ∧ final.val = n := by
  induction ids generalizing last with
  | nil =>
    simp [Outer.checkIds] at valid
    exact ⟨last,rfl,valid⟩
  | cons id ids ih =>
    rw [Outer.checkIds] at valid
    split at valid
    next bounds =>
      have small := U64.le_max next
      have exactId := val_word (by omega : id ≤ 18446744073709551615)
      have good : valid_row last (word id) next = ok true := by
        unfold valid_row
        change (if last.val < (word id).val then ok (decide ((word id).val < next.val))
                else ok false) = _
        simp [exactId,bounds.1,bounds.2]
      rw [rowLoop,good,bind_ok]
      exact ih (word id) (by rwa [exactId])
    next => contradiction

def childLoop (parent : Word) : List Link → Result Bool
  | [] => ok true
  | l :: ls => do
    let good ← valid_child (word l.2) parent
    if good then childLoop parent ls else ok false

theorem checked_links (parent : Word) (ls : List Link)
    (back : ∀ c ∈ ls, c.2 < parent.val) : childLoop parent ls = ok true := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have lt := back l (by simp)
    have cap := U64.le_max parent
    have good : valid_child (word l.2) parent = ok true := by
      change ok (decide ((word l.2).val < parent.val)) = _
      rw [val_word (lt.le.trans cap),decide_eq_true lt]
    rw [childLoop,good,bind_ok]
    exact ih (fun x hx => back x (List.mem_cons_of_mem _ hx))

def encodeLink (l : Link) : Pair := (word l.1, word l.2)

def children : DiskPage → Option Collections.Stack
  | .leaf _ => none
  | .branch xs =>
    if h : xs.length ≤ 16 then
      some (alloc.vec.Vec.from (xs.map encodeLink) (by
        have cap := Usize.bounds_eq
        rw [List.length_map]
        simp [U32.max_eq,U64.max_eq] at cap
        omega))
    else none

theorem children_exact (p : DiskPage) (bound : (linksOf p).length ≤ 16)
    (keys : ∀ c ∈ linksOf p, c.1 ≤ maxId) (parent : Word)
    (back : ∀ c ∈ linksOf p, c.2 < parent.val) :
    Collections.childrenMatch (children p) p := by
  cases p with
  | leaf => rfl
  | branch xs =>
    change xs.length ≤ 16 at bound
    simp only [Collections.childrenMatch,children,bound,↓reduceDIte]
    refine ⟨_,rfl,?_⟩
    rw [alloc.vec.Vec.from_val,List.map_map]
    apply Eq.trans _ (List.map_id xs)
    apply List.map_congr_left
    intro c hc
    have key := keys c hc
    have lt := back c hc
    have cap := U64.le_max parent
    exact Prod.ext (val_word key) (val_word (lt.le.trans cap))

/-- No frame-read or traversal success is assumed. The file is the prefix
    published by the manifest. Payloads are canonical encodings of pages. -/
structure LayoutData (codec : Codec) (file : Bytes) where
  limit : Word
  length : limit.val = file.length
  next : Word
  valid : Link → Prop
  page : Link → DiskPage
  offsets : Link → List Nat
  ids : Link → List Nat
  stored : ∀ l, valid l → Stored codec file l.2 (page l)
  ordered : ∀ l, valid l → acceptable l.1 (page l) = true
  keys : ∀ l, valid l → ∀ c ∈ linksOf (page l), c.1 ≤ maxId
  back : ∀ l, valid l → ∀ c ∈ linksOf (page l), c.2 < l.2
  closed : ∀ l, valid l → ∀ c ∈ linksOf (page l), valid c
  addresses : ∀ l, valid l →
    offsets l = l.2 :: (linksOf (page l)).flatMap offsets
  records : ∀ l, valid l →
    ids l = Outer.leafIds (page l) ++ (linksOf (page l)).flatMap ids

variable {codec : Codec} {file : Bytes}

def extent (codec : Codec) (addr : Nat) (p : DiskPage) : Pair :=
  (word addr, word (addr + (frame codec p).length))

theorem record_exact (limit : Word) (len : limit.val = file.length)
    (raw : Stored codec file addr p) :
    live_frame (word addr) (extent codec addr p).2 limit =
      ok (some (extent codec addr p)) := by
  have bound := raw.bound
  have cap := U64.le_max limit
  have pos : 0 < (frame codec p).length := by simp [frame,le32]
  unfold live_frame extent
  split
  next lt =>
    split
    next => rfl
    next h =>
      change ¬ (word (addr + (frame codec p).length)).val ≤ limit.val at h
      rw [val_word (by omega)] at h
      omega
  next h =>
    change ¬ (word addr).val < (word (addr + (frame codec p).length)).val at h
    rw [val_word (by omega),val_word (by omega)] at h
    omega

def LayoutData.tree (d : LayoutData codec file) : Outer.TreeData codec file where
  valid := d.valid
  page := d.page
  offsets := d.offsets
  ids := d.ids
  limit := d.next.val
  extent l := extent codec l.2 (d.page l)
  decoded l h := by
    have raw := d.stored l h
    have bound := raw.bound
    have cap := U64.le_max d.limit
    have len := d.length
    refine ⟨raw.fits,raw.bytes,word l.2,(extent codec l.2 (d.page l)).2,d.limit,
      val_word (by omega),val_word (by omega),len,?_⟩
    rw [record_exact d.limit len raw,observe_ok]
    rfl
  fanout l h := by
    have valid := d.ordered l h
    cases eq : d.page l with
    | leaf => simp [linksOf]
    | branch xs =>
      rw [eq] at valid
      simp [acceptable] at valid
      simpa [linksOf] using valid.2.1
  back := d.back
  children := d.closed
  addresses := d.addresses
  records := d.records

/-- File callbacks model exact reads. Only the most recent row ID carries
    across calls; every page read starts with an absolute seek. -/
def readPage (codec : Codec) (file : Bytes) (limit next last : Word) (l : Pair) :
    Result (core.result.Result (Frame Pair) Fault × Word) := do
  let (result,_) ← read_frame (input codec) file l.2 limit
  match result with
  | .Err e => ok (.Err e,last)
  | .Ok (p,stop) =>
    let back ← childLoop l.2 (linksOf p)
    if back && acceptable l.1.val p then
      let bounds ← live_frame l.2 stop limit
      match bounds with
      | none => ok (.Err .length,last)
      | some (a,b) =>
        let rows ← rowLoop next last (Outer.leafIds p)
        match rows with
        | none => ok (.Err .invalidPage,last)
        | some n => ok (.Ok ⟨a,b,children p⟩,n)
    else ok (.Err .invalidPage,last)

def reader (codec : Codec) (file : Bytes) (limit next : Word) : Collections.Reader Word Fault :=
  ⟨readPage codec file limit next,fun w => w.val,.duplicate⟩

theorem reads (d : LayoutData codec file) :
    Collections.Reads (reader codec file d.limit d.next) d.tree := by
  intro last l n valid rows
  change d.valid (natural l) at valid
  let p := d.page (natural l)
  have raw : Stored codec file l.2.val p := d.stored _ valid
  obtain ⟨tail,done⟩ := read_stored codec file l.2 d.limit p d.length raw
  obtain ⟨final,step,value⟩ := checked_rows (Outer.leafIds p) d.next last rows
  have back : ∀ c ∈ linksOf p, c.2 < l.2.val := d.back _ valid
  have accepted : acceptable l.1.val p = true := d.ordered _ valid
  have recorded := record_exact d.limit d.length raw
  unfold extent at recorded
  rw [word_val] at recorded
  refine ⟨final,⟨l.2,word (l.2.val + (frame codec p).length),children p⟩,
    ?_,value,?_,children_exact p (d.tree.fanout _ valid) (d.keys _ valid) l.2 back⟩
  · simp only [reader,readPage,done,bind_ok,uncurry,checked_links l.2 _ back,
      accepted,recorded,step,Bool.true_and,↓reduceIte]
  · change (_,_) = extent codec l.2.val p
    simp [extent]

theorem traversal (d : LayoutData codec file) (root : Option Pair)
    (normal : Outer.Normal d.tree (root.map natural).toList) :
    ∃ out, walk_pages (Collections.ops (reader codec file d.limit d.next))
      (Collections.initialState Fault 0#u64 root) = ok (.Ok (),out) ∧
      Walk codec file (root.map natural).toList out.live.toList ∧
      ∀ addr, (∃ g ∈ out.live.toList, g.1.val = addr) ↔
        ∃ link ∈ (root.map natural).toList, PathTo codec file link addr := by
  exact Collections.total_exact _ d.tree (reads d) _ _ (Collections.initial_pending _ _) rfl rfl normal

theorem recovery (run : Maintained depth name codec s image)
    (d : LayoutData codec (image.durable.take (image.roots s.visible.number).endPos))
    (root : Option Pair)
    (manifest : root.map natural = (image.roots s.visible.number).tree)
    (normal : Outer.Normal d.tree (image.roots s.visible.number).tree.toList)
    (gs : List Pair) (eof lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (limit : eof.val = image.durable.length)
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s.afterConfirm kind disk next) (tail : Bytes) :
    ∃ out, walk_pages (Collections.ops (reader codec
      (image.durable.take (image.roots s.visible.number).endPos) d.limit d.next))
      (Collections.initialState Fault 0#u64 root) = ok (.Ok (),out) ∧
      (nonoverlap 0 out.live.toList →
       scan (boundaries eof 0#u64 out.live.toList) 4096 = ok (gs.map natural) →
       next.visible = s.visible ∧ Recent next.visible s.confirmed ∧
       (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
         (image.roots next.visible.number)).map View.contents = some next.visible.view.contents) := by
  exact Collections.recovery run d.tree _ (reads d) 0#u64 root manifest rfl normal gs eof lo size
    start stop cut page len limit found restart tail

end PersistCollectionsProofKernel.Maintenance.PageRead
