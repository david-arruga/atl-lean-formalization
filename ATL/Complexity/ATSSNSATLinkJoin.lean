import ATL.Complexity.ATSSNSATLinkControl

/-! Indexed row access. The prefix contains the same local clauses
at each level. Quotient and remainder by three select a history
position and a control clause in the suffix. -/
namespace ATL.Complexity.ATSSNSAT.Link
open ATSClauses.CNF

variable {m n p : Nat}

abbrev Address (n p : Nat) := Sum (Fin n) (Fin p × Fin 3)

def locate (j : Fin (n+3*p)) : Address n p :=
  if h : j.val < n then .inl ⟨j.val,h⟩
  else .inr (⟨(j.val-n)/3,by omega⟩,⟨(j.val-n)%3,by omega⟩)

theorem covers (a : Address n p) : ∃ j, locate j = a := by
  rcases a with i | ⟨t,k⟩
  · exact ⟨⟨i.val,by omega⟩,by simp [locate,i.isLt]⟩
  · refine ⟨⟨n+3*t.val+k.val,by omega⟩,?_⟩
    rw [locate,dif_neg (by dsimp only; omega)]
    apply congrArg Sum.inr
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

variable (x : ATSClauses.Instance m n) (slot : Bool → Fin p → Fin m)

def fetch (r : Fin p) : Address n p → Triple m p
  | .inl j => fun i =>
    let l := x.clause j i
    (.inl l.1,l.2)
  | .inr (t,k) => control slot r t k

def join : Instance m (n+3*p) p where
  clause r j := fetch x slot r (locate j)
  earlier := by
    intro r j i t h
    cases e : locate j with
    | inl u => simp only [e,fetch,reduceCtorEq] at h
    | inr v =>
      rw [e] at h
      exact control_earlier slot r v.1 v.2 i t h
  positive := by have := x.positive; omega

theorem join_iff (r : Fin p) (v : Fin m → Bool) (z : Fin p → Bool) :
    Satisfied (join x slot) r (Sum.elim v z) ↔
      (∀ j, Wins v (x.clause j)) ∧ ∀ t, pins slot r t v z := by
  change (∀ j, hits (Sum.elim v z) (fetch x slot r (locate j))) ↔ _
  constructor
  · intro h
    have read (a : Address n p) : hits (Sum.elim v z) (fetch x slot r a) := by
      obtain ⟨j,rfl⟩ := covers a
      exact h j
    refine ⟨fun j => read (.inl j),fun t => (control_iff ..).mp ?_⟩
    exact fun k => read (.inr (t,k))
  · rintro ⟨h,g⟩ j
    rcases locate j with k | ⟨t,i⟩
    · exact h k
    · exact (control_iff ..).mpr (g t) i

end ATL.Complexity.ATSSNSAT.Link
