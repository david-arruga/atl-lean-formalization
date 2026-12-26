import ATL.Encoding.GuardedCollect
import ATL.Encoding.GuardedDisjunction
import ATL.Encoding.GuardedChoicesGame

/-! Menu cardinalities and atomic replacements for renumbering.
Each occurrence can regenerate its own short representative list.
The bound includes these repeated scans. -/
namespace ATL.Encoding.Guarded.Compression
variable {k p q : Nat} (r : Row k p q)

def replace (a : Fin k) (v : Nat) : Bill (Guard k) :=
  let t := fetch r a
  let g := restrictAtom a v t.out
  ⟨g.out,t.cost + g.cost⟩

theorem replace_eval (j : Joint (dims r)) (a : Fin k) (v : Nat) :
    (replace r a v).out.eval (values j) = true ↔ values (expand r j) a = v := by
  simp only [replace,fetch_out]
  exact restrictAtom_eval a v (menu r a) (values j) (j a).isLt

theorem replace_size (a : Fin k) (v : Nat) : (replace r a v).out.size ≤ (replace r a v).cost :=
  Nat.le_trans (restrictAtom_size ..) (Nat.le_add_left ..)

theorem menu_short (a : Fin k) : (menu r a).length ≤ formulaSize r.program + 1 :=
  Nat.le_trans (menu_length r a) (Nat.succ_le_succ (Nat.le_trans
    (local_le (fun i => (mentions r.program i).length) a) (mentions_le r.program)))

theorem square (x : Nat) : x+1 ≤ (x+1)^2 := by
  rw [Nat.pow_two]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem replace_cost (a : Fin k) (v : Nat) :
    (replace r a v).cost ≤ 88*(formulaSize r.program+1)^2 := by
  have t := fetch_cost r a
  have u := restrictAtom_cost a v (menu r a)
  have := menu_short r a
  have := square (formulaSize r.program)
  simp only [replace,fetch_out]
  omega

def cardinality (a : Fin k) : Bill Block.Positive :=
  let t := fetch r a
  let l := FromATS.count t.out
  have h : l.out = (menu r a).length := by simp only [l,t,FromATS.count_spec,fetch_out]
  ⟨⟨l.out,h.symm ▸ reps_pos ..⟩,t.cost + l.cost + 1⟩

theorem cardinality_out (a : Fin k) : (cardinality r a).out = dims r a := by
  apply Subtype.ext
  simp only [cardinality,FromATS.count_spec,fetch_out]
  rfl

theorem cardinality_cost (a : Fin k) :
    (dims r a).val + 1 ≤ (cardinality r a).cost ∧
    (cardinality r a).cost ≤ 68*(formulaSize r.program+1)^2 := by
  have t := fetch_cost r a
  have := menu_short r a
  have := square (formulaSize r.program)
  simp only [cardinality,FromATS.count_spec,fetch_out,dims]
  omega

def lengths := batch (cardinality r)

theorem lengths_out : (lengths r).out = (List.finRange k).map (dims r) := by
  simp only [lengths,batch_out,cardinality_out]

theorem lengths_bound :
    k + Listed.choices (dims r) ≤ (lengths r).cost ∧
    (lengths r).cost ≤ 68*(formulaSize r.program+1)^2*k + 4*k + 2 := by
  have t := sum_constant (fun a => (cardinality r a).cost) _ (fun a => (cardinality_cost r a).2)
  have b : Listed.choices (dims r) ≤ sum (fun a => (cardinality r a).cost) :=
    GameBounds.sum_mono _ _ _ (fun a => Nat.le_trans (Nat.le_succ _) (cardinality_cost r a).1)
  rw [lengths,batch_cost]
  omega

end ATL.Encoding.Guarded.Compression
