import ATL.Complexity.RootRow

/-! Address-major root choices and their fixed-width successor fields. -/
namespace ATL.Complexity.RootSuccessors
open ClaimGame ClaimGame.Stream Encoding Circular

variable {n a H : Nat}

def moveId (i : Index H) (s : Fin (3+a)) (q : Fin n) : Fin (rootCount n a H) :=
  (choices (Node.root : Node n a H)).encode (i,(symbols a).decode s,q)

theorem move_number (i : Index H) (s : Fin (3+a)) (q : Fin n) :
    (moveId i s q).val = (3+a)*n*i.val + (n*s.val + q.val) := by
  change (3+a)*n*i.val + (n*((symbols a).encode ((symbols a).decode s)).val + q.val) = _
  rw [(symbols a).encode_decode]

/-- Every control is visited, including controls that have no answer. -/
def movesInOrder (n a H : Nat) :=
  (List.finRange (width H)).flatMap fun i =>
    (List.finRange (3+a)).flatMap fun s =>
      (List.finRange n).map (moveId i s)

theorem ordered (n a H : Nat) : movesInOrder n a H = List.finRange (rootCount n a H) := by
  apply ClaimRows.same_ids
  have full : (List.finRange (rootCount n a H)).map Fin.val = List.range' 0 (rootCount n a H) := by
    simpa using (ClaimRows.consecutive_map (m := rootCount n a H) 0)
  rw [full,movesInOrder]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,move_number,← Nat.add_assoc,
    ClaimRows.consecutive_map,ClaimRows.blocks]
  simpa only [Nat.zero_add] using ClaimRows.blocks 0 (width H) ((3+a)*n)

theorem endpoints (D : Machine n a) (H : Nat) :
    let first : Fin n := ⟨0,Nat.zero_lt_of_lt D.start.isLt⟩
    let last : Fin n := ⟨n-1,by have := D.start.isLt; omega⟩
    (moveId (⟨0,by unfold width; omega⟩ : Index H) (⟨0,by omega⟩ : Fin (3+a)) first).val = 0 ∧
    (moveId (⟨width H-1,by unfold width; omega⟩ : Index H)
      (⟨3+a-1,by omega⟩ : Fin (3+a)) last).val + 1 = rootCount n a H := by
  simp only [move_number,Nat.mul_zero,Nat.zero_add,rootCount,true_and]
  have hn := D.start.isLt
  have hw : width H - 1 + 1 = width H := by unfold width; omega
  have ha : 3+a-1+1 = 3+a := by omega
  have e := congrArg (fun x => n*x) ha
  have f := congrArg (fun x => (3+a)*n*x) hw
  change n*(3+a-1+1) = n*(3+a) at e
  change (3+a)*n*(width H-1+1) = (3+a)*n*width H at f
  rw [Nat.mul_succ,Nat.mul_comm n (3+a)] at e
  rw [Nat.mul_succ] at f
  rw [Nat.mul_comm (width H)]
  omega

def destination (D : Machine n a) (i : Index H) (s : Fin (3+a)) (q : Fin n) :
    StateId n a H :=
  if D.answer q = some true then
    (states n a H).encode (.claim (Fin.last H) i ⟨(symbols a).decode s,some q⟩)
  else (states n a H).encode .lose

theorem target_eq (D : Machine n a) (G : Board n a H)
    (i : Index H) (s : Fin (3+a)) (q : Fin n) :
    target D G .root (moveId i s q) = destination D i s q := by
  have decoded : (actions (Node.root : Node n a H) (owner .root)).decode
      (moveId i s q) rfl = (i,(symbols a).decode s,q) :=
    (choices (Node.root : Node n a H)).decode_encode (i,(symbols a).decode s,q)
  unfold target
  rw [decoded,step,destination]
  split <;> rfl

theorem destination_number (D : Machine n a) (i : Index H) (s : Fin (3+a)) (q : Fin n) :
    (destination D i s q).val = if D.answer q = some true then
      3 + (width H * cellCount n a * H +
        (cellCount n a * i.val + ((1+n)*s.val + (1+q.val)))) else 2 := by
  rw [destination]
  split
  · rw [ClaimAdvance.claim_number]
    change 3 + (width H * cellCount n a * H + (cellCount n a * i.val +
      ((1+n)*((symbols a).encode ((symbols a).decode s)).val + (1+q.val)))) = _
    rw [(symbols a).encode_decode]
  · rfl

def bits (D : Machine n a) (H : Nat) : Word :=
  (List.finRange (width H)).flatMap fun i =>
    (List.finRange (3+a)).flatMap fun s =>
      (List.finRange n).flatMap fun q => putIndex (destination D i s q) []

theorem bits_eq (D : Machine n a) (G : Board n a H) :
    bits D H = RootRow.successors D G := by
  let field : Fin (rootCount n a H) → Word := fun u => putIndex (target D G .root u) []
  change _ = (List.finRange (rootCount n a H)).flatMap field
  rw [← ordered]
  simp only [movesInOrder,List.flatMap_assoc,List.flatMap_map,bits]
  simp only [field,target_eq]

theorem field_length (D : Machine n a) (i : Index H) (s : Fin (3+a)) (q : Fin n) :
    (putIndex (destination D i s q) []).length = indexWidth (stateCount n a H) := by
  rw [putIndex_length]
  rfl

theorem bits_length (D : Machine n a) (H : Nat) :
    (bits D H).length = rootCount n a H * indexWidth (stateCount n a H) := by
  have fixed {α : Type} (l : List α) (f : α → Word) (d : Nat)
      (h : ∀ x, (f x).length = d) : (l.flatMap f).length = l.length * d := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  unfold bits
  rw [fixed _ _ ((3+a)*(n*indexWidth (stateCount n a H))),List.length_finRange]
  · simp only [rootCount,Nat.mul_assoc]
  intro i
  rw [fixed _ _ (n*indexWidth (stateCount n a H)),List.length_finRange]
  intro s
  rw [fixed _ _ (indexWidth (stateCount n a H)) (field_length D i s),List.length_finRange]

/-- Consume one binary field at a time without materializing the list of moves. -/
def visitAll {σ : Type} (D : Machine n a) (H : Nat) (emit : σ → Bool → σ) (z : σ) :=
  visit (width H) (fun u i =>
    visit (3+a) (fun v s =>
      visit n (fun acc q => index emit (destination D i s q) acc) v) u) z

theorem visit_eq_bits {σ : Type} (D : Machine n a) (H : Nat)
    (emit : σ → Bool → σ) (z : σ) :
    visitAll D H emit z = (bits D H).foldl emit z := by
  simp only [visitAll,visit_eq,index,emitIndex_eq,bits,List.foldl_flatMap]

/-- The suffix after the root row is untouched. This is a word identity. -/
theorem after_root (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let Q := stateCount n a H
    let R := rootCount n a H
    let L := RootRow.start Q + (R+4)
    let word := streamedWord D k w
    word.take (L + R * indexWidth Q) = word.take L ++ bits D H := by
  intro H Q R L word
  obtain ⟨tail,eq⟩ := RootRow.split_stream D k w
  rw [← RootRow.prefix_eq,← bits_eq] at eq
  have le : L ≤ word.length := by
    have e := congrArg List.length eq
    change word.length = (word.take L ++ bits D H ++ tail).length at e
    rw [List.length_append,List.length_append,List.length_take,bits_length] at e
    have pos : 0 < R := Nat.mul_pos (by unfold width; omega)
      (Nat.mul_pos (by omega) (Nat.zero_lt_of_lt D.start.isLt))
    have extra := Nat.mul_pos pos (indexWidth_pos Q)
    change word.length = min L word.length + R * indexWidth Q + tail.length at e
    omega
  have len : (word.take L ++ bits D H).length = L + R * indexWidth Q := by
    rw [List.length_append,List.length_take,Nat.min_eq_left le,bits_length]
  rw [← len]
  exact (congrArg (List.take (word.take L ++ bits D H).length) eq).trans
    (by rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length])

end ATL.Complexity.RootSuccessors
