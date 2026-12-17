import ATL.Complexity.SATPlayerAll

/-! Inspect every slot and every coalition bit with fixed finite
control. This checks nonemptiness and properness. Equality of
the coalitions at different slots is a separate condition. -/
namespace ATL.Complexity.SATRegisterTeams
open Encoding SATCanvas SATRegisterAddress SATSlotCoverage SATSlotLogic
open TypeElimination.Voting

def grand := SATPlayerAll.machine SATRegisterBit.machine
def vacant := SATPlayerAll.machine (invert SATRegisterBit.machine)
def proper := combine (fun a b => !a && !b) grand vacant
def machine := SATRegisterAll.machine (SATRegisterVisit.free proper)
def perTeam (n : Nat) := SATPlayerAll.clock n (SATRegisterBit.clock n)
def cost (n : Nat) := SATRegisterAll.clock n (SATRegisterVisit.freeCost n (perTeam n+perTeam n))

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "s" => SATRegisterTape.tape x a b SATPins.empty

def inside (j : Index x) (u : Fin x.players) := (ownerOf x.tree j)[u.val]
def good (j : Index x) :=
  (!(List.finRange x.players).all (inside x j)) &&
  (!(List.finRange x.players).all (fun u => !(inside x j u)))

theorem grand_call {j : Index x} {i : Nat} {g : Bool} (h : Address x j i g) :
    Runs grand i s ((List.finRange x.players).all (inside x j)) (perTeam B) :=
  SATPlayerAll.call x a b i _ _ _ h (SATRegisterOwner.call x a b h)

theorem vacant_call {j : Index x} {i : Nat} {g : Bool} (h : Address x j i g) :
    Runs vacant i s ((List.finRange x.players).all (fun u => !(inside x j u))) (perTeam B) :=
  SATPlayerAll.call x a b i _ _ _ h (fun u => (SATRegisterOwner.call x a b h u).invert)

theorem one {j : Index x} {i : Nat} {g : Bool} (h : Address x j i g) :
    Runs proper i s (good x j) (perTeam B+perTeam B) :=
  (grand_call x a b h).combine (fun y z => !y && !z) (vacant_call x a b h)

theorem call :
    Runs machine (-3) s ((List.finRange (slots x.tree).length).all (good x)) (cost B) := by
  apply SATRegisterAll.call
  apply SATRegisterVisit.adapt
  exact fun _ _ _ h => one x a b h

theorem spec :
    (List.finRange (slots x.tree).length).all (good x) = true ↔
      ∀ j : Index x, (∃ u, inside x j u = true) ∧ (∃ u, inside x j u = false) := by
  simp only [List.all_eq_true,List.mem_finRange,true_implies,good,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff]
  apply forall_congr'
  intro j
  grind

end ATL.Complexity.SATRegisterTeams
