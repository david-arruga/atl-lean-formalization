import ATL.Complexity.CPreMembership

/-! Without external dimensions or a tag, a length does not describe
a row layout. The same eight bits admit two legal opposite answers.
Both rows have one player, at least two actions and at least two states. -/
namespace ATL.CPreCircuit.Ambiguity

def mask : Fin 1 → Bool := fun _ => true
def goal : Fin 3 → Bool := fun u => u.val == 2
def empty : Fin 2 → Bool := fun _ => false
def left : Fin (2^1) → Fin 3 := fun i => if i.val == 0 then 2 else 0
def right : Fin (5^1) → Fin 2 := fun i => if i.val < 2 then 1 else 0

def payload {k q p : Nat} (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) :
    Fin (rawLength k q p) → Bool := fun i => raw C S t i.val

theorem identical : payload mask goal left = payload mask empty right := by
  funext i
  exact (by decide : ∀ i : Fin 8, raw mask goal left i.val = raw mask empty right i.val) i

theorem winning : Guarantees (by decide : 0 < 2) mask goal left := by
  apply (checked_iff ..).mp
  decide

theorem losing : ¬ Guarantees (by decide : 0 < 5) mask empty right := by
  rw [← checked_iff]
  decide

/-- This refutes only a dimension-free interpretation of untagged
strings, even for algorithms of unrestricted complexity. -/
theorem no_raw_decoder :
    ¬ ∃ decode : (N : Nat) → (Fin N → Bool) → Bool,
      ∀ (k q p : Nat) (_ : 0 < k) (_ : 1 < q) (hp : 2 ≤ p)
        (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q),
        decode (rawLength k q p) (payload C S t) = true ↔ Guarantees (by omega : 0 < p) C S t := by
  rintro ⟨decode,h⟩
  have a := (h 1 3 2 (by decide) (by decide) (by decide) mask goal left).mpr winning
  have b := h 1 2 5 (by decide) (by decide) (by decide) mask empty right
  exact losing (b.mp ((congrArg (decode 8) identical).symm.trans a))

end ATL.CPreCircuit.Ambiguity
