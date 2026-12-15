import ATL.Encoding.ProbeBudget

/-! Count the entries constructed at every depth of the two side lists.
The suffix list is built once, then reused for every head action. -/
namespace ATL.Encoding.ProfileCost
open FiniteCGS

variable {k q p : Nat}

def build : {n : Nat} → (d : Fin n → Nat) →
    ((a : Fin n) → List (Fin (d a))) → List ((a : Fin n) → Fin (d a)) × Nat
  | 0, _, _ => ([fun a => Fin.elim0 a],1)
  | n+1, d, choices =>
    let tail := build (fun i : Fin n => d i.succ) (fun i => choices i.succ)
    let out := (choices 0).flatMap fun a => tail.1.map fun b => Fin.cases a b
    (out,tail.2+out.length)

theorem erase (d : Fin k → Nat) (choices : (a : Fin k) → List (Fin (d a))) :
    (build d choices).1 = profiles d choices := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [build,profiles,ih]

theorem bound (d : Fin k → Nat) (choices : (a : Fin k) → List (Fin (d a)))
    (pos : ∀ a, 0 < d a) (le : ∀ a, (choices a).length ≤ d a) :
    (build d choices).1.length ≤ actionProduct d ∧
    (build d choices).2 ≤ (k+1) * actionProduct d := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    let tail := fun i : Fin k => d i.succ
    let opts := fun i : Fin k => choices i.succ
    obtain ⟨len,old⟩ := ih tail opts (fun i => pos i.succ) (fun i => le i.succ)
    have size : (build d choices).1.length ≤ actionProduct d := by
      rw [build,actionProduct]
      dsimp only
      rw [ProfileRank.length_fixed _ _ (build tail opts).1.length (by intro a; rw [List.length_map])]
      exact Nat.mul_le_mul (le 0) len
    have grow : actionProduct tail ≤ actionProduct d :=
      Nat.le_mul_of_pos_left _ (pos 0)
    refine ⟨size,?_⟩
    rw [Nat.succ_mul (k+1)]
    exact Nat.add_le_add (Nat.le_trans old (Nat.mul_le_mul_left _ grow)) size

variable (S : FiniteCGS k q p)

def side (c : Fin k → Bool) (s : Fin q) := build (S.moveCount s) fun a =>
  if c a then List.finRange (S.moveCount s a) else [⟨0,S.moves_pos s a⟩]

theorem side_le (c : Fin k → Bool) (s : Fin q) :
    (side S c s).2 ≤ (k+1)*actionProduct (S.moveCount s) := by
  apply (bound _ _ (S.moves_pos s) _).2
  intro a
  split
  · simp
  · exact S.moves_pos s a

theorem same (c : Fin k → Bool) (target : Fin q → Bool) (s : Fin q) :
    ((side S c s).1.any fun h =>
      (side S (fun a => !(c a)) s).1.all fun r =>
        target (S.transition s (fun a => if c a then h a else r a))) =
      (S.cpreStats c target s).1 := by
  rw [(S.cpreStats_spec ..).1]
  simp only [side,erase]
  rfl

def count (c : Fin k → Bool) (s : Fin q) :=
  (side S c s).2 + (side S (fun a => !(c a)) s).2

theorem sweep (c : Fin k → Bool) :
    ((List.finRange q).map (count S c)).sum ≤ 2*(k+1)*S.transitionCount := by
  unfold transitionCount
  generalize List.finRange q = states
  induction states with
  | nil => simp
  | cons s states ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_assoc,Nat.two_mul]
    exact Nat.add_le_add (side_le ..) (side_le ..)

end ATL.Encoding.ProfileCost
