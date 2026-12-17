import ATL.Complexity.SATVoteDecode

/-! Guards on encoded votes. A negative vote claiming slot i already
identifies the required coalition when checking that very slot. -/
namespace ATL.Complexity.SATVoteGuard
open TypeElimination.Voting SATVoteDecode
variable {n m : Nat}

abbrev Votes (n : Nat) := Fin n → Sum Nat Nat

def positive (c : Vector Bool n) (v : Votes n) (i : Nat) :=
  ∀ a : Fin n, c[a.val] = true → v a = .inl i

def negative (c : Vector Bool n) (v : Votes n) (i : Nat) :=
  (∀ a : Fin n, c[a.val] = true) ∨
    (Vector.ofFn (fun a => (v a).isLeft) = c ∧
      (outsider c).map v = some (.inr i))

instance (c : Vector Bool n) (v : Votes n) (i : Nat) : Decidable (positive c v i) := by
  unfold positive; infer_instance

instance (c : Vector Bool n) (v : Votes n) (i : Nat) : Decidable (negative c v i) := by
  unfold negative; infer_instance

variable (o : Fin m → Vector Bool n) (v : Profile n m) (i : Fin m)

theorem pos : positive (o i) (raw v) i.val ↔
    ∀ a : Fin n, (o i)[a.val] = true → v a = .inl i := by
  unfold positive
  apply forall_congr'
  intro a
  unfold raw
  cases v a <;> simp [Fin.ext_iff]

theorem mask : Vector.ofFn (fun a => (raw v a).isLeft) = lowMask v := by
  unfold lowMask
  congr 1
  funext a
  unfold raw
  cases v a <;> rfl

theorem neg : negative (o i) (raw v) i.val ↔ negativeMatch o v i := by
  unfold negative negativeMatch
  rw [mask]
  apply or_congr_right
  by_cases h : lowMask v = o i
  · cases e : outsider (o i) with
    | none => simp [refutation,h,e]
    | some a =>
      cases t : v a with
      | inl j => simp [refutation,h,e,raw,t]
      | inr j =>
        by_cases eq : j = i
        · subst j; simp [refutation,h,e,raw,t]
        · simp [refutation,h,e,raw,t,eq,← Fin.ext_iff]
  · simp [refutation,h]

end ATL.Complexity.SATVoteGuard
