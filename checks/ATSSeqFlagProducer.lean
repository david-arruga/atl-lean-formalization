import ATL.Complexity.ATSFlagHardness

namespace ATL.Complexity.ATSRetained.Family.Level.Tests
open Encoding ATSSNSAT ATSClauses.CNF

private def localGame : ATSClauses.Instance 2 1 where
  positive := by decide
  clause _ i := (0,i == 2)

private def slot (b : Bool) (_ : Fin 2) : Fin 2 := if b then 1 else 0
private def game := Link.join localGame slot

#guard rows game 0 == table localGame ++ (List.finRange 6).map (controls slot 0)
#guard rows game 1 == table localGame ++ (List.finRange 6).map (controls slot 1)
#guard (bank game).length == 2
#guard (rows game 1).length == 7
#guard item (game.clause 0 2 1) == atom 1 false
#guard item (game.clause 1 2 1) == atom 2 false
#guard item (game.clause 1 3 2) == atom 2 true
#guard item (game.clause 1 5 1) == atom 1 false
#guard allowed game (.root 0) none (.inr 0) (.pattern 0 0 (fun _ => false))
#guard allowed game (.root 1) none (.inr 0) (.negative 0)
#guard allowed game (.root 1) none (.inr 0) (.root 0)
#guard !(allowed game (.root 1) none (.inr 1) (.root 1))
#guard allowed game (.negative 1) none (.inl 0) (.middle 1)
#guard allowed game (.middle 1) none (.inl 0) (.root 1)
#guard !(allowed game (.root 1) (some (.inr 0)) false (.root 0))
#guard allowed game (.root 1) (some (.inr 0)) false (.negative 0)

example {L : Language} (h : InDelta2P L) :
    HardWriter.Reduces L (fun w => ¬ATSSNSAT.Input.Legal w ∨ ATSOnWords.Holds w) := by
  apply listedHard _ h
  intro w ok
  simp [ok]

end ATL.Complexity.ATSRetained.Family.Level.Tests
