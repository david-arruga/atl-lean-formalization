import ATL.Complexity.SATLocate

/-! Compare any two marked occurrences selected by two temporary flags.
The caller pays for selection. This machine finds the flags, determines
both lengths, compares the intervals and deletes all temporary flags. -/
namespace ATL.Complexity.SATCompare
open Encoding SATPins SATIndex SATLocate DecisionLink DecisionSeq

abbrev machine := follow SATLocate.machine SATClear.machine

def budget (n : Nat) := 85*(n+5)^5

theorem time (n : Nat) : SATLocate.budget n + SATClear.budget n ≤ budget n := by
  have large : 5*(n+5)^2 ≤ (n+5)^5 := by
    rw [show 5 = 3+2 by rfl,Nat.pow_add]
    have h : 3+2 ≤ (n+(3+2))^3 := Nat.le_trans (by decide : 5 ≤ 5^3)
      (Nat.pow_le_pow_left (by omega) _)
    exact Nat.mul_le_mul_right _ h
  have small : (n+1)*(4*n+25)+(8*n+32)+6*n+23 ≤ 5*(n+5)^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,
      Nat.mul_left_comm n 4,Nat.mul_comm n 5,Nat.mul_comm n 25]
    omega
  unfold SATLocate.budget SATLocate.cost SATEnd.budget SATClear.budget SATEqual.price budget
  omega

variable (x : FormulaInput)
local notation "s" => result x
local notation "B" => List.length (encodeFormula x)

theorem call (pos : 0 < x.players) (u i j : Nat) (hu : u ≤ B)
    (mi : (BitTrack.read (s i)).1 = true) (mj : (BitTrack.read (s j)).1 = true) :
    let read := SATIntervals.inspect x.players x.atoms (encodeFormula x)
    ∃ t ≤ budget B, Call machine u (store (starts i j) s) t
      (read i == read j) (endpoint x j) (store empty s) := by
  obtain ⟨li,hi⟩ := bounds x i mi
  obtain ⟨lj,hj⟩ := bounds x j mj
  obtain ⟨t,le,setup⟩ := both x pos u i j hu mi mj
  obtain ⟨v,lv,test⟩ := SATClear.compare x i j _ _ (Nat.le_of_lt li) (Nat.le_of_lt lj) hi hj
  obtain ⟨f,_,a,_⟩ := SATIntervals.marked x i mi
  obtain ⟨g,_,b,_⟩ := SATIntervals.marked x j mj
  have eq : (SATEqual.part (encodeFormula x) i (endpoint x i) ==
      SATEqual.part (encodeFormula x) j (endpoint x j)) =
      (SATIntervals.inspect x.players x.atoms (encodeFormula x) i ==
       SATIntervals.inspect x.players x.atoms (encodeFormula x) j) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,a,b,Option.some.injEq]
    exact SATIntervals.compare a b
  rw [eq] at test
  exact ⟨_,Nat.le_trans (Nat.add_le_add le lv) (time B),pass setup test⟩

theorem prepared (w : Word) :
    ∃ t ≤ SATPrepare.budget w.length, SATPrepare.machine.FirstHalt w t
      (SATInput.parse w).isSome ∧ ∀ y, SATInput.parse w = some y →
      let v := (SATPrepare.machine.run w t).tape
      ∀ i j : Nat, (BitTrack.read (v i)).1 = true → (BitTrack.read (v j)).1 = true →
        let read := SATIntervals.inspect y.players y.atoms w
        ∃ d ≤ budget w.length, Call machine w.length (store (starts i j) v) d
          (read i == read j) (endpoint y j) (store empty v) := by
  obtain ⟨t,le,halt,post⟩ := SATPrepare.complete w
  refine ⟨t,le,halt,?_⟩
  intro y h
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
  dsimp only
  rw [(post y h).2]
  exact fun i j => call y pos _ i j (Nat.le_refl _)

end ATL.Complexity.SATCompare
