import ATL.Complexity.SATLastBit

/-! Agreement with a single reference mask decides pairwise equality,
including the vacuous case with no retained requests. -/
namespace ATL.Complexity.SATSameTeam
open Encoding SATCanvas SATRegisterAddress SATRegisterTeams SATSlotCoverage SATSlotLogic
open TypeElimination.Voting

def compareBit := combine (· == ·) SATRegisterBit.machine SATLastBit.machine
def compareTeam := SATPlayerAll.machine compareBit
def machine := SATRegisterAll.machine (SATRegisterVisit.free compareTeam)
def perSlot (n : Nat) := SATPlayerAll.clock n (SATRegisterBit.clock n+SATLastBit.clock n)
def clock (n : Nat) := SATRegisterAll.clock n (SATRegisterVisit.freeCost n (perSlot n))

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "s" => SATRegisterTape.tape x a b SATPins.empty

def agrees (j : Index x) :=
  (List.finRange x.players).all fun u =>
    inside x j u == inside x (SATLastSlot.last x (Nat.zero_lt_of_lt j.isLt)) u
def result := (List.finRange m).all (agrees x)

theorem one {j : Index x} {i : Nat} {g : Bool} (h : Address x j i g) :
    Runs compareTeam i s (agrees x j) (perSlot B) := by
  apply SATPlayerAll.call x a b i _ _ _ h
  intro u
  exact (SATRegisterOwner.call x a b h u).combine (· == ·)
    (SATLastBit.call x a b i h.inside (Nat.zero_lt_of_lt j.isLt) u)

theorem call : Runs machine (-3) s (result x) (clock B) := by
  apply SATRegisterAll.call
  apply SATRegisterVisit.adapt
  exact fun _ _ _ h => one x a b h

theorem spec : result x = true ↔ ∀ i j : Index x, ownerOf x.tree i = ownerOf x.tree j := by
  simp only [result,agrees,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq,inside]
  constructor
  · intro h i j
    apply Vector.ext
    intro k hk
    exact (h i ⟨k,hk⟩).trans (h j ⟨k,hk⟩).symm
  · intro h i u
    rw [h i (SATLastSlot.last x (Nat.zero_lt_of_lt i.isLt))]

end ATL.Complexity.SATSameTeam
