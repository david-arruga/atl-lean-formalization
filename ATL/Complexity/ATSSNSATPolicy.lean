import ATL.Complexity.ATSSNSATCorrect

/-! A single state-based strategy works at every true root and every
sufficient nesting depth. Choose local witnesses for true levels and
announce the same vector of answers everywhere. These choices prove
the strategic statement of LMO08, Lemma 3.11. The game generator
needs neither the witnesses nor the answers. -/
namespace ATL.Complexity.ATSSNSAT
open Encoding.Guarded
variable {m n p : Nat} (x : Instance m n p) (r : Fin p)

def accepts (u : Fin m → Bool) : Bool :=
  (List.finRange n).all fun j =>
    (List.finRange 3).any fun i =>
      bits x r j (Sum.elim u (answer x)) i == (x.clause r j i).2

theorem accepts_iff (u : Fin m → Bool) :
    accepts x r u = true ↔ Satisfied x r (Sum.elim u (answer x)) := by
  simp [accepts,Satisfied,marked]

def localBits : Fin m → Bool :=
  ((Cube.vertices m).find? (accepts x r)).getD (fun _ => false)

def assignment := Sum.elim (localBits x r) (answer x)

theorem assignment_valid (yes : answer x r = true) :
    Satisfied x r (assignment x r) := by
  unfold assignment localBits
  cases e : (Cube.vertices m).find? (accepts x r) with
  | none =>
    obtain ⟨u,h⟩ := (solves x r).mp yes
    exact False.elim (List.find?_eq_none.mp e u (Cube.vertices_mem u)
      ((accepts_iff x r u).mpr h))
  | some u => exact (accepts_iff x r u).mp (List.find?_some e)

/-- Only choices at roots can influence the successor. -/
def policy : (system x).toModel.PositionalStrategy coalition :=
  fun s a => match a with
    | none => fun h => False.elim h
    | some i => fun _ => match s with
      | .root u => assignment x u i
      | _ => false

theorem verifies_false (k : Nat) (lt : r.val < k) (no : answer x r = false) :
    Done x k (.negative r) := by
  let j : Profile m n p := play (fun _ => false) (.inl ⟨0,x.positive⟩)
  apply (done_iff ..).mpr
  refine .inr ⟨j,rfl,j,?_⟩
  intro h
  exact Bool.false_ne_true (no.symm.trans ((correct x r k lt).mp h))

/-- After one compatible step we have reached the right side of
until, or have strictly decreased the level while keeping it true. -/
theorem descent (k : Nat) (lt : r.val ≤ k) (yes : answer x r = true)
    (s : State n p) (step : (system x).toModel.moveOutcome coalition (.root r)
      (policy x (.root r)) s) :
    Done x k s ∨ ∃ u : Fin p, u.val < r.val ∧ answer x u = true ∧ s = .root u := by
  obtain ⟨j,ok,e⟩ := step
  have locked : (fun a => (j (some a) : Bool)) = assignment x r :=
    funext fun a => ok (some a) trivial
  have result : land x r (assignment x r) (test x r (j none)) = s := by
    rw [← locked]
    exact e
  rw [← result]
  have hit (l : Fin n) : Done x k (.pattern r l (bits x r l (assignment x r))) :=
    (done_iff ..).mpr (.inl ((label_pattern ..).mpr (assignment_valid x r yes l)))
  cases (j none : Challenge n p) with
  | inl l => exact .inl (hit l)
  | inr u =>
    rw [test]
    split
    · rename_i earlier
      change Done x k (sign u (answer x u)) ∨ _
      cases h : answer x u with
      | false => exact .inl (verifies_false x u k (by omega) h)
      | true =>
        refine .inr ⟨u,earlier,h,?_⟩
        change sign u (answer x u) = _
        rw [h]; rfl
    · exact .inl (hit _)

end ATL.Complexity.ATSSNSAT
