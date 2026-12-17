import ATL.Complexity.SATSameTeam

/-! Recognize the exact structural hypothesis used by the ordered-pair
reduction. This test is independent of the current row and snapshot. -/
namespace ATL.Complexity.SATCommonCheck
open Encoding SATCanvas SATSlotLogic SATCommonVotes SATChildView SATRegisterTeams
open TypeElimination.Voting

def machine := combine (· && ·) SATLastSlot.any
  (combine (· && ·) SATSameTeam.machine SATRegisterTeams.machine)
def clock (n : Nat) := SATLastSlot.cost n+n+4+(SATSameTeam.clock n+SATRegisterTeams.cost n)

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)

def result := decide (0 < m) && (SATSameTeam.result x && (List.finRange m).all (good x))

theorem spec : result x = true ↔ Common x := by
  rw [result,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,SATSameTeam.spec,
    SATRegisterTeams.spec]
  exact ⟨fun ⟨pos,same,h⟩ => ⟨pos,same,fun i => (h i).1,fun i => (h i).2⟩,
    fun h => ⟨h.nonzero,h.same,fun i => ⟨h.member i,h.outside i⟩⟩⟩

theorem call (a b : Ink) :
    Runs machine (-3) (SATRegisterTape.tape x a b SATPins.empty) (result x) (clock B) :=
  (SATLastSlot.exists_call x a b SATPins.empty).combine (· && ·)
    ((SATSameTeam.call x a b).combine (· && ·) (SATRegisterTeams.call x a b))

theorem row (w v d : Word) :
    Runs machine (-3) (clean (SATBankTape.atRow x w v d)) (result x) (clock B) := by
  rw [← SATChildView.blank x w v d]
  have r := call x (paint (SATReadRows.output x) (-2) (B+2) w (SATSnapshot.bank v d))
    (paint (SATReadRows.output x) (-2) (B+2) (SATMaskTrace.zero (SATTableCounter.dim x))
      (SATTypeBits.bits v))
  rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean] at r
  exact r

end ATL.Complexity.SATCommonCheck
