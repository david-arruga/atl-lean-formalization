import ATL.Complexity.ATSSNSAT

/-! The clause test fixes three assignment bits. A request to verify
an earlier answer fixes just the sign of that answer. Both kinds of
test have a unique result even with repeated or opposite literals. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p) (r : Fin p)

def bits (j : Fin n) (v : Var m p → Bool) : Pattern :=
  fun i => v (x.clause r j i).1

def marked (j : Fin n) (b : Pattern) := ∃ i, b i = (x.clause r j i).2

def label : State n p → Fin 2 → Bool
  | .middle _, a => a == 0
  | .pattern u j b, a =>
    a == 1 && (List.finRange 3).any fun i => b i == (x.clause u j i).2
  | _, _ => false

theorem label_pattern (j : Fin n) (b : Pattern) :
    label x (.pattern r j b) 1 = true ↔ marked x r j b := by
  simp [label,marked]

/-- A non-earlier request repeats the first clause test. This keeps
the challenge indices independent of the current level. -/
def test : Challenge n p → Challenge n p
  | .inl j => .inl j
  | .inr u => if u.val < r.val then .inr u else .inl ⟨0,x.positive⟩

def challenger : Challenge n p → State n p → Bool
  | .inl j, .pattern t k _ => t == r && k == j
  | .inr u, .root t | .inr u, .negative t => t == u
  | _, _ => false

def permits (a : Var m p) (d : Bool) : State n p → Bool
  | .pattern _ j b =>
    (List.finRange 3).all fun i => decide ((x.clause r j i).1 ≠ a) || b i == d
  | .root u => decide (a ≠ .inr u) || d
  | .negative u => decide (a ≠ .inr u) || !d
  | .middle _ => false

def sign (u : Fin p) (d : Bool) : State n p :=
  if d then .root u else .negative u

def land (v : Var m p → Bool) : Challenge n p → State n p
  | .inl j => .pattern r j (bits x r j v)
  | .inr u => sign u (v (.inr u))

variable (v : Var m p → Bool)

theorem permits_pattern (t : Fin p) (j : Fin n) (b : Pattern) :
    (∀ a, permits x r a (v a) (.pattern t j b) = true) ↔ b = bits x r j v := by
  simp only [permits,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro h
    funext i
    exact (h (x.clause r j i).1 i).resolve_left (fun f => f rfl)
  · rintro rfl a i
    by_cases e : (x.clause r j i).1 = a
    · exact .inr (congrArg v e)
    · exact .inl e

theorem permits_root (u : Fin p) :
    (∀ a, permits x r a (v a) (.root u) = true) ↔ v (.inr u) = true := by
  simp only [permits,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact (h (.inr u)).resolve_left (fun f => f rfl)
  · intro h a
    by_cases e : a = .inr u
    · exact .inr ((congrArg v e).trans h)
    · exact .inl e

theorem permits_negative (u : Fin p) :
    (∀ a, permits x r a (v a) (.negative u) = true) ↔ v (.inr u) = false := by
  simp only [permits,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro h
    exact (h (.inr u)).resolve_left (fun f => f rfl)
  · intro h a
    by_cases e : a = .inr u
    · exact .inr ((congrArg v e).trans h)
    · exact .inl e

theorem land_spec (c : Challenge n p) (s : State n p) :
    (challenger r c s = true ∧ ∀ a, permits x r a (v a) s = true) ↔
      s = land x r v c := by
  cases c with
  | inl j =>
    cases s <;> simp [challenger,land,permits_pattern,and_assoc]
    rintro rfl rfl; rfl
  | inr u =>
    cases s <;> cases h : v (.inr u) <;>
      simp [challenger,land,permits_root,permits_negative,sign,h] <;> rintro rfl <;> exact h

end ATL.Complexity.ATSSNSAT
