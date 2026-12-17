import ATL.Complexity.SATFullClaims

/-! Inspect a source tag before checking membership. A missing
claim or a non-temporal occurrence needs no witness table. -/
namespace ATL.Complexity.SATFullGuard
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATLocalRead SATLocalBranch SATQueryLogic SATSite SATIntervals SATDirectionLabels
open SATLocalNode (g u)

def probe := choose (tag g) (claim false) (choose (tag u) (claim true) (const false))

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]
local notation "a" => SATMembership.ink x p (SATSnapshot.bank v d)

def needed : InputFormula x.players x.atoms → Bool
  | .until c f z => decide (InputFormula.until c f z ∈ r)
  | .always c f => decide (InputFormula.neg (.always c f) ∈ r)
  | _ => false

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i)
    (o : Nat) (f : InputFormula x.players x.atoms) (h : At x o f) :
    Tests probe o (home x a) (needed x v i f) (5*price B) := by
  have typed := isType_of_mem ((SATBankLoop.invariant x reach).2.subset
    (List.getElem_mem (l := rows x v) i.isLt))
  have event (e : Eventuality x.players x.atoms) (t : At x o (SATWitnessPort.target x e).2) :=
    (SATDirectionLabels.call x e v p d i (SATSnapshot.bank v d) pos cur typed o t).1
  rw [show 5*price B = 2*price B+(2*price B+price B) by omega]
  apply branch (header a h g rfl)
  cases f with
  | always c f => exact (event (.escape c f) h).raise (by omega)
  | «until» c f z =>
    exact branch (header a h u rfl) (M := claim true) (N := const false) (event (.reach c f z) h)
  | atom _ | neg _ | disj _ _ | next _ _ =>
    exact branch (header a h u rfl) (M := claim true) (N := const false)
      ((constant _ _ false).raise (Nat.zero_le _))

end ATL.Complexity.SATFullGuard
