import ATL.Complexity.SATVoteWork

/-! Charge the full fixed bank once, including dead slots, before the
dense eager profile search. -/
namespace ATL.Complexity.SATVoteBound
open Encoding SATVoteTape SATVoteSlots SATLive SATTableCounter SATRowInterface
open SATCounterLayout SATBankTape SATChoices TypeElimination.Voting

def counted (t : DecisionLink.Tape SATCanvas.space) (b : Nat) :=
  let s := SATMaskTypes.input (physical t)
  let xs := expand s b
  let a := SATVoteWork.measure (players s b) (extract xs)
    (SATMaskTypes.current (physical t) b) (children t xs)
  (a.1,2^xs.length+a.2)

theorem readback (t : DecisionLink.Tape SATCanvas.space) (b : Nat) :
    (counted t b).1 = evaluate t b := SATVoteWork.agrees ..

variable (x : FormulaInput) (v u w : Word)
local notation "B" => List.length (encodeFormula x)

theorem live_count : (rows x v).length ≤ 2^dim x := by
  have h {α : Type} (xs : List α) (bs : Word) : (pick xs bs).length ≤ xs.length := by
    induction xs generalizing bs with
    | nil => simp [pick]
    | cons a xs ih =>
      cases bs with
      | nil => simp [pick]
      | cons b bs => cases b <;> simp [pick] <;> have := ih bs <;> omega
  rw [← SATLive.size]
  exact h _ _

theorem cost (h : Fits x v) :
    let m := (slots x.tree).length
    (counted (atRow x w v u) B).2 =
      2^dim x+(m+m+1)^x.players*(1+3*x.players+(rows x v).length*(1+m)) := by
  simp only [counted,SATVoteWork.exact_count,atRow,SATMaskTypes.projection,header,compiled]
  rw [← atRow,live _ _ _ _ h,expands]
  simp only [List.length_map,dim,(SATRetain.size x).1]

theorem budget (h : Fits x v) (pos : 0 < x.players) :
    (counted (atRow x w v u) B).2 ≤ 2^(6*B)*(3+7*B) := by
  have ok := (SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩
  have len := SATInput.size ok
  have slot := (slots_size x.tree).2
  have d := Nat.pow_le_pow_right (n := 2) (by decide) (SATEnumerate.capacity x)
  have r := Nat.le_trans (live_count x v) d
  have a : 1+3*x.players ≤ 2^(4*B)*(1+3*B) :=
    Nat.le_trans (by omega : 1+3*x.players ≤ 1+3*B) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have b := Nat.mul_le_mul r (by omega : 1+(slots x.tree).length ≤ 1+4*B)
  have c := Nat.add_le_add a b
  rw [← Nat.mul_add] at c
  have e := Nat.mul_le_mul (SATVoteDigits.bound ok) c
  rw [← Nat.mul_assoc,← Nat.pow_add,show 2*B+4*B = 6*B by omega] at e
  have y := Nat.le_trans d (Nat.pow_le_pow_right (by decide) (by omega : 4*B ≤ 6*B))
  rw [cost _ _ _ _ h,show 3+7*B = 1+(1+3*B+(1+4*B)) by omega,Nat.mul_add (2^(6*B)) 1,Nat.mul_one]
  exact Nat.add_le_add y e

end ATL.Complexity.SATVoteBound
