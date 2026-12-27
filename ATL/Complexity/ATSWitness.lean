import ATL.Complexity.ATSReplaySetupSingle

/-! A bounded-length binary witness is itself transmitted with
a unary header and an arbitrary unused suffix. The bound depends
on the length of the actual question, not the available padding. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding

def parse (k : Nat) (q z : Word) : Option Word := do
  let (n,u) ← readHeader z
  if n ≤ (q.length+2)^k ∧ n ≤ u.length then some (u.take n) else none

theorem sound {k : Nat} {q z w : Word} (h : parse k q z = some w) :
    w.length ≤ (q.length+2)^k := by
  simp only [parse,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨n,u⟩,_,e⟩ := h
  dsimp only at e
  split at e
  · cases e; rw [List.length_take]; omega
  · contradiction

theorem complete (k : Nat) (q w tail : Word) (h : w.length ≤ (q.length+2)^k) :
    parse k q (putHeader w.length (w ++ tail)) = some w := by
  simp [parse,readHeader_putHeader,h]

def exponent (k : Nat) := k+6

end ATL.Complexity.ATSOracleTape.Witness
