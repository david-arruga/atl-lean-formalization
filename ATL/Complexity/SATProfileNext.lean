import ATL.Complexity.SATProfileLoop

/-! A conditional physical next test for arbitrary coalitions. Its
visitor must perform the live-child test for the displayed digits. -/
namespace ATL.Complexity.SATProfileNext
open Encoding SATProfileStrip SATProfileWorkspace SATProfileLoop SATVoteSearch
open SATIntervals TypeElimination.Voting DecisionLink

variable (x : FormulaInput)
local notation "n" => x.players
local notation "m" => List.length (slots x.tree)
local notation "w" => (m+m)
local notation "K" => (w+1)

theorem read (i : Fin (K^n)) (u : Fin n) :
    (code w n i.val)[u.val]? =
      some ((MoveTable.profileOfIndex (k := K) (by omega) i) u).val := by
  rw [profile w n i,SATVoteDigits.read]

theorem signed (pos : 0 < m) (i : Fin (K^n)) :
    SATVoteDecode.sign n ((slots x.tree).map SATVoteSlots.code) (code w n i.val) =
      SATVoteDecode.raw (signedVotes (ownerOf x.tree) pos
        (MoveTable.profileOfIndex (k := K) (by omega) i)) := by
  rw [profile w n i]
  exact SATVoteDecode.signed (slots x.tree) pos _

variable {a q : Nat} (M : Machine q (SATProfileWorkspace.width a)) (s : Tape a)
  (p : SATSlotRule.Row x) (rs : List (SATSlotRule.Row x)) (C : Nat)

def test (ds : List Nat) := child n ((slots x.tree).map SATVoteSlots.code)
  (p.map payload) (rs.map (List.map payload)) ds

theorem call (h : Visits M s w n C (test x p rs)) :
    ∃ t ≤ clock w n C, Call (run M) 0 (start s n w) t (survivesNext x.tree p rs)
      0 (start s n w) := by
  rw [← agrees,scan,List.length_map]
  exact SATProfileLoop.call M s w n C _ h

end ATL.Complexity.SATProfileNext
