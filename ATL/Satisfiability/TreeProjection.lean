import ATL.Satisfiability.TreeExecutable

/-! Ignore unused proposition numbers before generating letters. The
first occurrence of each atom provides a computable representative.
Repetition in the name list is harmless, as all reads use the same index. -/
namespace ATL.TreeAutomaton.Eval
open InputFormula Model.Moore FinalTree AlternatingTree
variable {n p r : Nat}

def ids (f : InputFormula n p) := occurrences f.decode

theorem ids_bound (f : InputFormula n p) : (ids f).length ≤ f.decode.nodeCount := by
  unfold ids
  induction f <;> simp only [InputFormula.decode,occurrences,List.length_cons,List.length_nil,
    List.length_append,Formula.nodeCount] <;> omega

def slot (f : InputFormula n p) (a : Fin p) : Fin (ids f).length :=
  if h : a ∈ ids f then ⟨_,List.idxOf_lt_length_of_mem h⟩
  else ⟨0,List.length_pos_of_mem (base_mem f.decode)⟩

theorem slot_ok (f : InputFormula n p) (a : Fin p) (h : a ∈ ids f) :
    (ids f).get (slot f a) = a := by
  simp only [slot,dif_pos h,List.get_eq_getElem]
  exact List.getElem_idxOf _

def rename (i : Fin p → Fin r) : InputFormula n p → InputFormula n r
  | .atom a => .atom (i a)
  | .neg f => .neg (rename i f)
  | .disj f g => .disj (rename i f) (rename i g)
  | .next C f => .next C (rename i f)
  | .always C f => .always C (rename i f)
  | .until C f g => .until C (rename i f) (rename i g)

theorem rename_eq (i : Fin p → Fin r) (f : InputFormula n p) :
    (rename i f).decode = number i f.decode := by
  induction f <;> simp_all [rename,InputFormula.decode,number]

def projected (f : InputFormula n p) := rename (slot f) f

theorem projected_length (f : InputFormula n p) :
    (projected f).decode.nodeCount = f.decode.nodeCount := by
  rw [projected,rename_eq,number_length]

theorem projected_sat (players : 0 < n) (f : InputFormula n p) :
    ConcurrentSat players (projected f).decode ↔ ConcurrentSat players f.decode := by
  rw [projected,rename_eq]
  constructor
  · rintro ⟨S, F, W, s, h⟩
    refine ⟨S, F, fun t a => W t (slot f a), s, ?_⟩
    rw [← number_truth (slot f) f.decode F _ W (fun _ _ _ => rfl)]
    exact h
  · rintro ⟨S, F, V, s, h⟩
    refine ⟨S, F, fun t j => V t ((ids f).get j), s, ?_⟩
    rw [number_truth (slot f) f.decode F V _ (fun t a mem => congrArg (V t) (slot_ok f a mem))]
    exact h

def search (f : InputFormula n p) := decideSAT (projected f)

theorem search_iff (players : 0 < n) (f : InputFormula n p) :
    search f = true ↔ ConcurrentSat players f.decode :=
  (decideSAT_iff players _).trans (projected_sat players f)

def directions (n m : Nat) := (uniformMoves n m) ^ n

def instanceData (f : InputFormula n p) :=
  data (uniformMoves_pos n (projected f).decode.nodeCount) (projected f)

theorem states_count (f : InputFormula n p) :
    (instanceData f).states.length = 2 * f.decode.nodeCount := by
  change (signed (projected f)).length = _
  rw [← signed_map,List.length_map,states_length,projected_length]

theorem alphabet_bound (f : InputFormula n p) :
    (instanceData f).alphabet.length ≤ 2 ^ f.decode.nodeCount := by
  change (bits (ids f).length).length ≤ _
  rw [bits_count]
  exact Nat.pow_le_pow_right (by decide) (ids_bound f)

end ATL.TreeAutomaton.Eval
