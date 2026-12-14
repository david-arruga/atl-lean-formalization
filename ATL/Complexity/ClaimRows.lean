import ATL.Complexity.PairTraversal

/-! Refine each visited pair by the fixed list of cell values. -/
namespace ATL.Complexity.ClaimRows
open ClaimGame ClaimGame.Stream PairTraversal

variable {n a H : Nat}

def time (q : Fin (count H)) : Fin (H+1) :=
  ⟨(coords H q.val).1,Nat.lt_succ_of_le (valid H q.val q.isLt).1⟩

def address (q : Fin (count H)) : Circular.Index H :=
  ⟨(coords H q.val).2,(valid H q.val q.isLt).2⟩

def index (q : Fin (count H)) (x : Fin (cellCount n a)) : StateId n a H :=
  (states n a H).encode (.claim (time q) (address q) ((cells n a).decode x))

theorem decoded (q : Fin (count H)) (x : Fin (cellCount n a)) :
    (states n a H).decode (index q x) =
      .claim (time q) (address q) ((cells n a).decode x) :=
  (states n a H).decode_encode _

theorem number (q : Fin (count H)) (x : Fin (cellCount n a)) :
    (index q x).val = 3 + cellCount n a * q.val + x.val := by
  rw [index,ClaimAdvance.claim_number,Numbering.encode_decode]
  have eq : Circular.width H * (time q).val + (address q).val = q.val :=
    index_coords H q.val
  rw [← eq,Nat.mul_add,Nat.mul_comm (Circular.width H),Nat.mul_assoc]
  simp only [Nat.add_assoc]

theorem block_size (n a H : Nat) : claims n a H = count H * cellCount n a := by
  unfold claims count
  exact (Nat.mul_assoc _ _ _).symm

theorem positive (n a H : Nat) : 0 < claims n a H := by
  rw [block_size]
  exact Nat.mul_pos (count_pos H) (Nat.mul_pos (by omega : 0 < 3+a) (by omega : 0 < 1+n))

/-- The state IDs for claims start immediately after root, win and lose. -/
def globalId (p : Fin (claims n a H)) : StateId n a H :=
  ⟨3+p.val,by unfold stateCount; omega⟩

def indices (n a H : Nat) : List (StateId n a H) :=
  (List.finRange (count H)).flatMap fun q =>
    (List.finRange (cellCount n a)).map (index q)

theorem consecutive_map {m : Nat} (s : Nat) :
    (List.finRange m).map (fun x => s + x.val) = List.range' s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map]
    change (List.finRange m).map (fun x => s + x.val) ++ [s+m] = _
    rw [ih]
    exact List.range'_append_1 (n := 1)

theorem blocks (start m C : Nat) :
    (List.finRange m).flatMap (fun q => List.range' (start+C*q.val) C) =
      List.range' start (m*C) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
    change (List.finRange m).flatMap (fun q => List.range' (start+C*q.val) C) ++
      (List.range' (start+C*m) C ++ []) = _
    rw [ih,List.append_nil,Nat.succ_mul,Nat.mul_comm C m,List.range'_append_1]

theorem interval (n a H : Nat) :
    (indices n a H).map Fin.val = List.range' 3 (claims n a H) := by
  unfold indices
  rw [List.map_flatMap,block_size]
  simp only [List.map_map,Function.comp_def,number,consecutive_map]
  exact blocks _ _ _

theorem length (n a H : Nat) : (indices n a H).length = claims n a H := by
  simpa using congrArg List.length (interval n a H)

theorem nodup_ids {m : Nat} {xs : List (Fin m)} (h : (xs.map Fin.val).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hy => h.1 (List.mem_map_of_mem hy),ih h.2⟩

theorem same_ids {m : Nat} {xs ys : List (Fin m)} (eq : xs.map Fin.val = ys.map Fin.val) :
    xs = ys := by
  apply List.ext_getElem
  · simpa using congrArg List.length eq
  · intro l hl hr
    apply Fin.ext
    have e := congrArg (fun xs => xs[l]?) eq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr,Option.map_some,Option.some.injEq] using e

theorem no_duplicates (n a H : Nat) : (indices n a H).Nodup := by
  apply nodup_ids
  rw [interval]
  exact List.nodup_range'

theorem ordered (n a H : Nat) :
    indices n a H = (List.finRange (claims n a H)).map globalId := by
  have eq : (indices n a H).map Fin.val =
      ((List.finRange (claims n a H)).map globalId).map Fin.val := by
    rw [interval,List.map_map]
    exact (consecutive_map 3).symm
  exact same_ids eq

/-- Pair and cell coordinates, with inverse laws supplied by Numbering. -/
def numbering (n a H : Nat) :
    Numbering (Fin (count H) × Fin (cellCount n a)) (claims n a H) :=
  let p := (Numbering.fin (count H)).prod (Numbering.fin (cellCount n a))
  { encode := fun z => Fin.cast (block_size n a H).symm (p.encode z)
    decode := fun y => p.decode (Fin.cast (block_size n a H) y)
    decode_encode := by intro z; simp
    encode_decode := by intro y; simp }

theorem encode (q : Fin (count H)) (x : Fin (cellCount n a)) :
    globalId ((numbering n a H).encode (q,x)) = index q x := by
  apply Fin.ext
  rw [number]
  exact (Nat.add_assoc 3 (cellCount n a * q.val) x.val).symm

theorem decode (p : Fin (claims n a H)) :
    let z := (numbering n a H).decode p
    (states n a H).decode (globalId p) =
      .claim (time z.1) (address z.1) ((cells n a).decode z.2) := by
  intro z
  have eq : globalId p = index z.1 z.2 := by
    rw [← encode]
    unfold z
    rw [Numbering.encode_decode]
  rw [eq,decoded]

theorem endpoints (n a H : Nat) :
    let first : Fin (claims n a H) := ⟨0,positive n a H⟩
    let last : Fin (claims n a H) := ⟨claims n a H - 1,by have := positive n a H; omega⟩
    (globalId first).val = 3 ∧ (globalId last).val + 1 = 3 + claims n a H ∧
      3 + claims n a H ≤ stateCount n a H := by
  have := positive n a H
  simp only [globalId,stateCount,Nat.add_zero,true_and]
  omega

theorem claim_iff (id : StateId n a H) :
    (∃ i j x, (states n a H).decode id = .claim i j x) ↔
      3 ≤ id.val ∧ id.val < 3 + claims n a H := by
  constructor
  · rintro ⟨i,j,x,eq⟩
    have back := (states n a H).encode_decode id
    rw [eq] at back
    rw [← back,ClaimAdvance.claim_number]
    have h := Nat.mul_le_mul_left (cellCount n a) j.isLt
    have t := Nat.mul_le_mul_left (Circular.width H * cellCount n a) i.isLt
    rw [Nat.mul_succ,Nat.mul_comm (cellCount n a) (Circular.width H)] at h
    rw [Nat.mul_succ,Nat.mul_comm _ (H+1)] at t
    unfold claims
    omega
  · rintro ⟨lo,hi⟩
    let p : Fin (claims n a H) := ⟨id.val-3,by omega⟩
    have e : id = globalId p := Fin.ext (by simp only [globalId,p]; omega)
    rw [e]
    exact ⟨_,_,_,decode p⟩

/-- The noncommutative fold matters because the order of emitted bits matters. -/
theorem nested_visit {σ : Type} (f : σ → StateId n a H → σ) (z : σ) :
    visit (count H) (fun acc q =>
      visit (cellCount n a) (fun s x => f s (index q x)) acc) z =
    visit (claims n a H) (fun s p => f s (globalId p)) z := by
  have eq := congrArg (fun ids => List.foldl f z ids) (ordered n a H)
  simp only [indices,List.foldl_flatMap,List.foldl_map] at eq
  simp only [visit_eq]
  exact eq

/-- All cell values at one pair use the same optional symbol. -/
def pairProbe (w : List Bool) (q : Fin (count H)) : Option Bool :=
  if (time q).val = 0 then w[(address q).val]? else none

theorem probe_eq (w : List Bool) (q : Fin (count H)) (x : Fin (cellCount n a)) :
    probe w ((states n a H).decode (index q x)) = pairProbe w q := by
  rw [decoded,pairProbe]
  generalize time q = i
  rcases i with ⟨_ | m,h⟩ <;> rfl

variable {σ : Type}

/-- An abstract consumer can share a single lookup across all cell codes. -/
def writeBlock (M : Machine n a) (emit : σ → Bool → σ) (H : Nat) (w : List Bool) (z : σ) :=
  visit (count H) (fun acc q =>
    let board := localBoard M H (pairProbe w q)
    visit (cellCount n a) (fun s x => row emit M board s (index q x)) acc) z

theorem writeBlock_eq (M : Machine n a) (emit : σ → Bool → σ) (H : Nat)
    (w : List Bool) (z : σ) :
    writeBlock M emit H w z =
      visit (claims n a H) (fun s p => row emit M (M.circle H w) s (globalId p)) z := by
  rw [← nested_visit (row emit M (M.circle H w)),← singleReadRow_eq]
  simp only [writeBlock,singleReadRow,probe_eq]

open Transducer Adjacent BinaryCounter RegisterAccess RegisterBranch

/-- At every verified loop entry, a single real lookup dispatches on the
symbol required by the entire cell block. Its continuation starts on
the same tape. This theorem concerns silent continuations only. -/
theorem dispatch {c k : Nat} {w : List Bool} {start u : Tape} {path : Nat → Tape}
    (walk : Walk c k w start (count (deadline k w.length)) path)
    (q : Fin (count (deadline k w.length))) (code : Fin (cellCount n a))
    (K : Option Bool → Routine) {f : Bool}
    (arm : Exec (0 : Position w) (offset c 0 w) (offset c 4 w)
      (K (pairProbe w q)) (path q.val) u f) :
    Exec (0 : Position w) (offset c 0 w) (offset c 4 w)
      (ClaimAddress.program k K) (path q.val) u f := by
  have eq := probe_eq w q code
  rw [decoded] at eq
  rw [← eq] at arm
  exact ClaimAddress.execute (time q) (address q) ((cells n a).decode code)
    (walk.state q.val (Nat.le_of_lt q.isLt)).counters K arm

end ATL.Complexity.ClaimRows
