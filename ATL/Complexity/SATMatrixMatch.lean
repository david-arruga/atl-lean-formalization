import ATL.Complexity.SATMatrixSweep

/-! A match visitor for two locally consistent masks. Only the vote
guard computations remain parameters of the visitor. -/
namespace ATL.Complexity.SATMatrixMatch
open Encoding SATCanvas SATSite SATLocalRead SATMatrixLogic SATSlotRule SATMatrixNode
open SATMatrixTape SATChildView SATQuerySweep SATChoices SATTableCounter TypeElimination Voting

def machine (A : Programs) :=
  combine (· && ·) (SATMatrixSweep.machine A false) (SATMatrixSweep.machine A true)

def budget (b c : Nat) := 2*SATMatrixSweep.budget b c

variable (r : Saved) (x : FormulaInput) (p w : Word) (a b : Ink) (A : Programs) (G : Guards) (C : Nat)
local notation "B" => List.length (encodeFormula x)

theorem call (pos : 0 < x.players) (hp : p.length = dim x) (hw : w.length = dim x)
    (tp : IsType x.tree (· ∈ pick (closure x.tree) p))
    (tw : IsType x.tree (· ∈ pick (closure x.tree) w)) (v : RootProfile x.tree)
    (ok : Correct x G v)
    (impl : Implements r x (SATMembership.ink x p a) (SATMembership.ink x w b) A G C) :
    Runs (machine A) (-3) (SATMatrixTape.board r (pairTape (frame x p a) (frame x w b)))
      (decide (Matches x.tree (pick (closure x.tree) p) (pick (closure x.tree) w) v))
      (budget B C) := by
  have h := SATMatrixSweep.call r x (SATMembership.ink x p a) (SATMembership.ink x w b) A G C
  have path := (h false pos impl).combine (· && ·) (h true pos impl)
  rw [home,home,SATQueryTape.clean,SATQueryTape.clean,SATMembership.selected a p hp,
    SATMembership.selected b w hw,agreement x G v _ _ tp tw ok] at path
  rw [budget,Nat.two_mul]
  exact path

end ATL.Complexity.SATMatrixMatch
