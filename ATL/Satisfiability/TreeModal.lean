import ATL.Satisfiability.TreeRecode
import ATL.Satisfiability.TreeAlphabet
import ATL.Satisfiability.Input

/-! Explicit modal evaluation. Full profiles represent proposals by
restriction. A second full profile represents any legal completion.
The test works for either sign with positive menu width. -/
namespace ATL.TreeAutomaton.Eval
open InputFormula
variable {n k p : Nat}

def agree (A : Vector Bool n) (u v : Fin n → Fin k) :=
  (List.finRange n).all fun i => !A[i.val] || decide (v i = u i)

theorem agree_iff (A : Vector Bool n) (u v : Fin n → Fin k) :
    agree A u v = true ↔ ∀ i, members A i → v i = u i := by
  simp only [agree,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,members]
  apply forall_congr'
  intro i
  cases A[i.val] <;> simp

def modalB (hk : 0 < k) (A : Vector Bool n) (b : Bool) (R : Dir n k → Bool) :=
  let ids := List.finRange (k^n)
  let ok (i j : Dir n k) :=
    agree A (MoveTable.profileOfIndex hk i) (MoveTable.profileOfIndex hk j)
  if b then ids.all fun i => ids.any fun j => ok i j && R j
  else ids.any fun i => ids.all fun j => !ok i j || R j

theorem modal_iff (hk : 0 < k) (A : Vector Bool n) (b : Bool) (R : Dir n k → Bool) :
    modalB hk A b R = true ↔ modal (members A) b (fun j => R j = true) := by
  let extend (m : (i : Fin n) → members A i → Fin k) (i : Fin n) :=
    if h : A[i.val] = true then m i h else ⟨0,hk⟩
  have ext (m : (i : Fin n) → members A i → Fin k) (i) (h : members A i) :
      extend m i = m i h := dif_pos h
  let prof := fun i : Dir n k => MoveTable.profileOfIndex hk i
  have rep (v : Fin n → Fin k) : prof (MoveTable.childIndex v) = v :=
    MoveTable.profile_index hk v
  cases b <;> simp only [modalB,modal,Bool.false_eq_true,if_false,if_true,List.all_eq_true,
    List.any_eq_true,List.mem_finRange,true_and,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_true]
  · constructor
    · rintro ⟨i,u⟩
      refine ⟨fun a _ => prof i a,fun j h => ?_⟩
      have g : agree A (prof i) (prof (MoveTable.childIndex j)) = true := by
        rw [rep,agree_iff]
        exact fun x k => h x k
      exact (u _).resolve_left (by rw [g]; decide)
    · rintro ⟨m,u⟩
      refine ⟨MoveTable.childIndex (extend m),fun j => ?_⟩
      by_cases t : agree A (prof (MoveTable.childIndex (extend m))) (prof j) = true
      · rw [rep,agree_iff] at t
        have h := u (prof j) (fun i a => (t i a).trans (ext m i a))
        exact Or.inr (by simpa only [prof,MoveTable.index_profile] using h)
      · exact Or.inl (Bool.eq_false_iff.mpr t)
  · constructor
    · intro u m
      obtain ⟨j,h,g⟩ := u (MoveTable.childIndex (extend m))
      change agree A (prof _) (prof j) = true at h
      rw [rep,agree_iff] at h
      exact ⟨prof j,fun i a => (h i a).trans (ext m i a),
        by simpa only [prof,MoveTable.index_profile] using g⟩
    · intro u i
      obtain ⟨j,h,g⟩ := u (fun a _ => prof i a)
      refine ⟨MoveTable.childIndex j,?_,g⟩
      rw [MoveTable.profile_index,agree_iff]
      exact fun a b => h a b

end ATL.TreeAutomaton.Eval
