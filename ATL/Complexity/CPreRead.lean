import ATL.Complexity.CPreLayout
import ATL.Complexity.CPreConflict

/-! Compare a block with each legal destination. A validity circuit
checks all blocks, even those never reached by a winning proposal.
An unused binary pattern fails the validity test. -/
namespace ATL.CPreCircuit
open Net Encoding
variable {k q p : Nat}

def equals (k : Nat) (i : Nat) (u : Fin q) :=
  Net.all (indexWidth q) fun j => .lit (destination k q i j.val) (digit u j)

def valid (k q p : Nat) :=
  Net.all (p^k) fun i => .any q fun u => equals k i.val u

def hits (k q : Nat) (i : Nat) :=
  Net.any q fun u => both (.lit (k+u.val) true) (equals k i u)

theorem equals_iff (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q)
    (i : Fin (p^k)) (u : Fin q) :
    (equals k i.val u).eval (raw C S t) = true ↔ t i = u := by
  simp only [equals,all_iff,lit_iff,raw_destination]
  exact ⟨digit_injective,fun h j => by rw [h]⟩

theorem hits_iff (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q)
    (i : Fin (p^k)) :
    (hits k q i.val).eval (raw C S t) = true ↔ S (t i) = true := by
  simp only [hits,any_iff,both_iff,lit_iff,raw_target,equals_iff]
  exact ⟨fun ⟨u,h,b⟩ => b.symm ▸ h,fun h => ⟨t i,h,rfl⟩⟩

theorem valid_iff (k q p : Nat) (w : Nat → Bool) :
    (valid k q p).eval w = true ↔
      ∃ C S t, ∀ i < rawLength k q p, w i = raw (k := k) (q := q) (p := p) C S t i := by
  simp only [valid,all_iff,any_iff,equals,lit_iff,← represents]

theorem equals_fits (k q p : Nat) (i : Fin (p^k)) (u : Fin q) :
    (equals k i.val u).Fits (rawLength k q p) 2 (indexWidth q + 1) := by
  simpa only [Nat.mul_one,equals] using fits_all (g := fun j : Fin (indexWidth q) =>
    Net.lit (destination k q i.val j.val) (digit u j))
    (fun j => fits_lit (destination_lt k q p i j))

def validSize (k q p : Nat) := p^k * (q * (indexWidth q + 1) + 1) + 1

theorem valid_fits (k q p : Nat) :
    (valid k q p).Fits (rawLength k q p) 4 (validSize k q p) :=
  fits_all fun i => fits_any fun u => equals_fits k q p i u

def hitSize (q : Nat) := q * (1 + (indexWidth q + 1) + 1) + 1

theorem hits_fits (k q p : Nat) (i : Fin (p^k)) :
    (hits k q i.val).Fits (rawLength k q p) 4 (hitSize q) := by
  apply fits_any
  intro u
  exact fits_both (fits_lit (by unfold rawLength; omega)) (equals_fits k q p i u)

end ATL.CPreCircuit
