import ATL.Complexity.ATSVerifierHistory

namespace ATL.Complexity.ATSVerifier.History.Tests
open Encoding ATSClauses

-- A slot is one integer offset in the initial witness block.
example (n a H p k : Nat) (b c : Bool) (t u : Fin p) :
    slot n a H p k b t = slot n a H p k c u ↔ b = c ∧ t = u := by
  rw [Fin.ext_iff]
  change (if b then p+t.val else t.val) = (if c then p+u.val else u.val) ↔ _
  cases b <;> cases c <;> simp [Fin.ext_iff] <;> omega

private def yes : Fin 1 → Bool := fun _ => true
private def no : Fin 1 → Bool := fun _ => false
private def empty : Fin 0 → Bool := Fin.elim0

#guard input [] empty empty [] == [false]
#guard input [false] yes no [true] == [true,false,false,true,false,true]
#guard input [] (fun i : Fin 2 => i.val == 0) (fun i => i.val == 1) [true] ==
  [false,true,false,false,true,true]
#guard (slot 5 0 7 3 2 false 2).val == 2
#guard (slot 5 0 7 3 2 true 2).val == 5

/-- On an empty source and a one-position history, accept exactly
a present entry with negative answer. Never inspect the last bit. -/
private def inspect : Machine 5 0 where
  start := 0
  answer q := if q.val < 3 then none else some (q.val == 3)
  transition q x :=
    if q.val == 0 then ⟨1,x,.right⟩
    else if q.val == 1 then ⟨if x = .input true then 2 else 4,x,.right⟩
    else ⟨if x = .input false then 3 else 4,x,.stay⟩

private def P (a b : Fin 1 → Bool) : Prop :=
  ∃ v, CNF.Holds (formula inspect 4 3 []) v ∧
    ∀ t : Fin 1, v (slot 5 0 4 1 1 false t) = a t ∧
      v (slot 5 0 4 1 1 true t) = b t

private theorem result (a b : Fin 1 → Bool) :
    P a b ↔ ∃ z : Word, z.length = 1 ∧ inspect.observe (input [] a b z) 4 = some true :=
  projection inspect 4 1 1 [] a b (by decide)

example : P yes no := (result yes no).mpr ⟨[true],rfl,rfl⟩

example : ¬ P yes yes := by
  intro h
  obtain ⟨z,_,e⟩ := (result yes yes).mp h
  have bad : inspect.observe (input [] yes yes z) 4 = some false := rfl
  rw [bad] at e
  contradiction

example : ¬ P no no := by
  intro h
  obtain ⟨z,_,e⟩ := (result no no).mp h
  have bad : inspect.observe (input [] no no z) 4 = some false := rfl
  rw [bad] at e
  contradiction

end ATL.Complexity.ATSVerifier.History.Tests
