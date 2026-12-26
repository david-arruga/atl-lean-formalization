import ATL.Complexity.CPreCircuit
import ATL.Complexity.CPreProfiles

/-! A disagreement on a selected coordinate exempts a completion.
The test for different action digits is done when wiring the circuit.
Only the coalition bits are read at runtime. -/
namespace ATL.CPreCircuit
open Net MoveTable
variable {k p N : Nat}

def reject := Net.any 0 Fin.elim0

theorem reject_fits (N : Nat) : reject.Fits N 1 1 := by
  exact fits_any (d := 0) (s := 0) fun i => Fin.elim0 i

theorem reject_false (w : Nat → Bool) : reject.eval w = false := rfl

def conflict (hp : 0 < p) (i j : Fin (p^k)) :=
  Net.any k fun a =>
    if profileOfIndex hp j a = profileOfIndex hp i a then reject else .lit a.val true

theorem conflict_fits (hp : 0 < p) (i j : Fin (p^k)) (h : k ≤ N) :
    (conflict hp i j).Fits N 2 (k+1) := by
  have t : k + 1 = k * 1 + 1 := by simp
  rw [t]
  apply fits_any
  intro a
  split
  · exact reject_fits _
  · exact fits_lit (Nat.lt_of_lt_of_le a.isLt h)

theorem conflict_iff (hp : 0 < p) (i j : Fin (p^k)) (C : Fin k → Bool)
    (w : Nat → Bool) (hc : ∀ a : Fin k, w a.val = C a) :
    (conflict hp i j).eval w = true ↔
      ¬ (∀ a, C a = true → profileOfIndex hp j a = profileOfIndex hp i a) := by
  rw [conflict,any_iff]
  constructor
  · rintro ⟨a,u⟩ h
    split at u
    · simp [reject_false] at u
    · rename_i e
      exact e (h a ((hc a).symm.trans (lit_iff.mp u)))
  · intro h
    by_cases b : ∃ a, C a = true ∧ profileOfIndex hp j a ≠ profileOfIndex hp i a
    · obtain ⟨a,c,e⟩ := b
      exact ⟨a,by rw [if_neg e,lit_iff,hc,c]⟩
    · exact False.elim (h fun a u => Classical.byContradiction fun e => b ⟨a,u,e⟩)

end ATL.CPreCircuit
