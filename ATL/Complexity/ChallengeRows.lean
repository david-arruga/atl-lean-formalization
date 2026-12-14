import ATL.Complexity.ClaimRows

/-! The final state block contains predecessor times and triples of cells. -/
namespace ATL.Complexity.ChallengeRows
open ClaimGame ClaimGame.Stream
open ClaimRows (consecutive_map blocks same_ids nodup_ids)

variable {n a H : Nat}

def count (H : Nat) := H * Circular.width H
def start (n a H : Nat) := 3 + claims n a H

def time (q : Fin (count H)) : Fin H :=
  ⟨q.val / Circular.width H,(Nat.div_lt_iff_lt_mul (PairTraversal.width_pos H)).mpr q.isLt⟩

def address (q : Fin (count H)) : Circular.Index H :=
  ⟨q.val % Circular.width H,Nat.mod_lt _ (PairTraversal.width_pos H)⟩

theorem challenge_number (t : Fin H) (i : Circular.Index H) (v : Triple n a) :
    ((states n a H).encode (.challenge t i v)).val =
      start n a H + (Circular.width H * tripleCount n a * t.val +
        (tripleCount n a * i.val + ((triples n a).encode v).val)) := by
  unfold start
  rw [Nat.add_assoc]
  rfl

def index (q : Fin (count H)) (x : Fin (tripleCount n a)) : StateId n a H :=
  (states n a H).encode (.challenge (time q) (address q) ((triples n a).decode x))

theorem decoded (q : Fin (count H)) (x : Fin (tripleCount n a)) :
    (states n a H).decode (index q x) =
      .challenge (time q) (address q) ((triples n a).decode x) :=
  (states n a H).decode_encode _

theorem number (q : Fin (count H)) (x : Fin (tripleCount n a)) :
    (index q x).val = start n a H + tripleCount n a * q.val + x.val := by
  rw [index,challenge_number,Numbering.encode_decode]
  have eq : Circular.width H * (time q).val + (address q).val = q.val :=
    Nat.div_add_mod _ _
  rw [← eq,Nat.mul_add,Nat.mul_comm (Circular.width H),Nat.mul_assoc]
  simp only [Nat.add_assoc]

theorem block_size (n a H : Nat) : challenges n a H = count H * tripleCount n a := by
  unfold challenges count
  exact (Nat.mul_assoc _ _ _).symm

def globalId (p : Fin (challenges n a H)) : StateId n a H :=
  ⟨start n a H+p.val,by unfold stateCount start; omega⟩

def indices (n a H : Nat) : List (StateId n a H) :=
  (List.finRange (count H)).flatMap fun q =>
    (List.finRange (tripleCount n a)).map (index q)

theorem interval (n a H : Nat) :
    (indices n a H).map Fin.val = List.range' (start n a H) (challenges n a H) := by
  unfold indices
  rw [List.map_flatMap,block_size]
  simp only [List.map_map,Function.comp_def,number,consecutive_map]
  exact blocks _ _ _

theorem length (n a H : Nat) : (indices n a H).length = challenges n a H := by
  simpa using congrArg List.length (interval n a H)

theorem no_duplicates (n a H : Nat) : (indices n a H).Nodup := by
  apply nodup_ids
  rw [interval]
  exact List.nodup_range'

theorem ordered (n a H : Nat) :
    indices n a H = (List.finRange (challenges n a H)).map globalId := by
  have eq : (indices n a H).map Fin.val =
      ((List.finRange (challenges n a H)).map globalId).map Fin.val := by
    rw [interval,List.map_map]
    exact (consecutive_map (start n a H)).symm
  exact same_ids eq

/-- Pair and triple coordinates, with inverse laws supplied by Numbering. -/
def numbering (n a H : Nat) :
    Numbering (Fin (count H) × Fin (tripleCount n a)) (challenges n a H) :=
  let p := (Numbering.fin (count H)).prod (Numbering.fin (tripleCount n a))
  { encode := fun z => Fin.cast (block_size n a H).symm (p.encode z)
    decode := fun y => p.decode (Fin.cast (block_size n a H) y)
    decode_encode := by intro z; simp
    encode_decode := by intro y; simp }

theorem encode (q : Fin (count H)) (x : Fin (tripleCount n a)) :
    globalId ((numbering n a H).encode (q,x)) = index q x := by
  apply Fin.ext
  rw [number]
  exact (Nat.add_assoc (start n a H) (tripleCount n a * q.val) x.val).symm

theorem decode (p : Fin (challenges n a H)) :
    let z := (numbering n a H).decode p
    (states n a H).decode (globalId p) =
      .challenge (time z.1) (address z.1) ((triples n a).decode z.2) := by
  intro z
  have eq : globalId p = index z.1 z.2 := by
    rw [← encode]
    unfold z
    rw [Numbering.encode_decode]
  rw [eq,decoded]

/-- The noncommutative fold matters because the order of emitted bits matters. -/
theorem nested_visit {σ : Type} (f : σ → StateId n a H → σ) (z : σ) :
    visit (count H) (fun acc q =>
      visit (tripleCount n a) (fun s x => f s (index q x)) acc) z =
    visit (challenges n a H) (fun s p => f s (globalId p)) z := by
  have eq := congrArg (fun ids => List.foldl f z ids) (ordered n a H)
  simp only [indices,List.foldl_flatMap,List.foldl_map] at eq
  simp only [visit_eq]
  exact eq

theorem ends_at_state_count (n a H : Nat) :
    start n a H + challenges n a H = stateCount n a H := by
  unfold start stateCount
  omega

theorem empty (n a : Nat) : indices n a 0 = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [length]
  simp [challenges]

theorem endpoints (n a H : Nat) (pos : 0 < H) :
    ∃ first last : Fin (challenges n a H),
      (globalId first).val = start n a H ∧ (globalId last).val+1 = stateCount n a H := by
  have C : 0 < cellCount n a := Nat.mul_pos (by omega : 0 < 3+a) (by omega : 0 < 1+n)
  have D : 0 < tripleCount n a := Nat.mul_pos C (Nat.mul_pos C C)
  have size : 0 < challenges n a H :=
    Nat.mul_pos pos (Nat.mul_pos (PairTraversal.width_pos H) D)
  refine ⟨⟨0,size⟩,⟨challenges n a H-1,by omega⟩,rfl,?_⟩
  have := ends_at_state_count n a H
  simp only [globalId]
  omega

theorem challenge_iff (id : StateId n a H) :
    (∃ t i v, (states n a H).decode id = .challenge t i v) ↔ start n a H ≤ id.val := by
  constructor
  · rintro ⟨t,i,v,h⟩
    have eq := (states n a H).encode_decode id
    rw [h] at eq
    rw [← eq,challenge_number]
    omega
  · intro lo
    have := ends_at_state_count n a H
    let p : Fin (challenges n a H) := ⟨id.val-start n a H,by omega⟩
    have eq : id = globalId p := Fin.ext (by simp only [globalId,p]; omega)
    rw [eq]
    exact ⟨_,_,_,decode p⟩

theorem no_request (id : StateId n a H) (lo : start n a H ≤ id.val) :
    request ((states n a H).decode id) = none := by
  obtain ⟨t,i,v,eq⟩ := (challenge_iff id).mpr lo
  rw [eq]
  rfl

/-- All three moves lead to claims at the stored predecessor time. -/
theorem premise_order (M : Machine n a) (G : Board n a H)
    (t : Fin H) (i : Circular.Index H) (v : Triple n a) :
    let s := Node.challenge t i v
    (List.finRange (ownerCount s)).map (target M G s) =
      [ (states n a H).encode (.claim t.castSucc (G.left i) v.1),
        (states n a H).encode (.claim t.castSucc i v.2.1),
        (states n a H).encode (.claim t.castSucc (G.right i) v.2.2) ] := by
  rfl

variable {σ : Type}

/-- The circular neighbours are independent of the source word. -/
def emitRow (emit : σ → Bool → σ) (t : Fin H) (i : Circular.Index H)
    (v : Triple n a) (z : σ) : σ :=
  let enc := (states n a H).encode
  let z := header emit 3 (header emit 1 (emit z false))
  let z := Stream.index emit (enc (.claim t.castSucc (Circular.left i) v.1)) z
  let z := Stream.index emit (enc (.claim t.castSucc i v.2.1)) z
  Stream.index emit (enc (.claim t.castSucc (Circular.right i) v.2.2)) z

theorem emitRow_eq (M : Machine n a) (w : List Bool) (emit : σ → Bool → σ)
    (q : Fin (count H)) (x : Fin (tripleCount n a)) (z : σ) :
    emitRow emit (time q) (address q) ((triples n a).decode x) z =
      row emit M (M.circle H w) z (index q x) := by
  unfold row
  rw [decoded]
  rfl

def writeBlock (n a H : Nat) (emit : σ → Bool → σ) (z : σ) : σ :=
  visit (count H) (fun acc q =>
    visit (tripleCount n a) (fun s x =>
      emitRow emit (time q) (address q) ((triples n a).decode x) s) acc) z

theorem writeBlock_eq (M : Machine n a) (emit : σ → Bool → σ) (H : Nat)
    (w : List Bool) (z : σ) :
    writeBlock n a H emit z =
      visit (challenges n a H) (fun s p => row emit M (M.circle H w) s (globalId p)) z := by
  rw [← nested_visit (row emit M (M.circle H w))]
  unfold writeBlock
  have eq := emitRow_eq (H := H) M w emit
  simp only [eq]

theorem writeBlock_zero (n a : Nat) (emit : σ → Bool → σ) (z : σ) :
    writeBlock n a 0 emit z = z := by
  have zero : count 0 = 0 := by simp [count]
  have nil : List.finRange (count 0) = [] := by apply List.eq_nil_of_length_eq_zero; simp [zero]
  simp only [writeBlock,visit_eq,nil,List.foldl_nil]

def initial (n a H : Nat) : List (StateId n a H) :=
  let enc := (states n a H).encode
  [enc .root,enc .win,enc .lose]

/-- Together the three blocks cover the entire table in canonical order. -/
theorem all_indices (n a H : Nat) :
    initial n a H ++ ClaimRows.indices n a H ++ indices n a H =
      List.finRange (stateCount n a H) := by
  apply same_ids
  have init : (initial n a H).map Fin.val = List.range' 0 3 := rfl
  have full : (List.finRange (stateCount n a H)).map Fin.val =
      List.range' 0 (stateCount n a H) := by
    simpa using (consecutive_map (m := stateCount n a H) 0)
  rw [List.map_append,List.map_append,init,ClaimRows.interval,interval,full]
  have first := List.range'_append_1 (s := 0) (m := 3) (n := claims n a H)
  simp only [Nat.zero_add] at first
  rw [first]
  have last := List.range'_append_1 (s := 0) (m := start n a H) (n := challenges n a H)
  rw [Nat.zero_add,ends_at_state_count] at last
  exact last

def writeRows (M : Machine n a) (emit : σ → Bool → σ) (H : Nat) (w : List Bool) (z : σ) :=
  let z := (initial n a H).foldl (row emit M (M.circle H w)) z
  let z := ClaimRows.writeBlock M emit H w z
  writeBlock n a H emit z

theorem writeRows_eq (M : Machine n a) (emit : σ → Bool → σ) (H : Nat)
    (w : List Bool) (z : σ) :
    writeRows M emit H w z = visit (stateCount n a H) (row emit M (M.circle H w)) z := by
  dsimp only [writeRows]
  rw [ClaimRows.writeBlock_eq,writeBlock_eq M emit H w]
  simp only [visit_eq,← all_indices n a H,List.foldl_append,ClaimRows.ordered,ordered,List.foldl_map]

end ATL.Complexity.ChallengeRows
