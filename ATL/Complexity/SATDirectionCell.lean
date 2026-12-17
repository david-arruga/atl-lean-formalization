import ATL.Complexity.SATDirectionLabels

/-! A single physical program for one witness cell. The source tag
selects reach or escape. All exits restore the tape at the delimiter. -/
namespace ATL.Complexity.SATDirectionCell
open Encoding SATDirectionMark SATDirectionTape SATDirectionProfile SATWitnessPort
open SATSlotCoverage SATRegisterAddress SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting
open SATDirectionAll (base)
open SATDirectionLabels (claim goal)

def localTest (M : SATQueryTape.Proc) := main (SATMatrixTape.work (SATSlotLogic.parent M).2)
def branch (y : Bool) := BooleanLink.machine (· && ·) (localTest (claim y))
  (BooleanLink.machine (· || ·) (localTest (goal y)) (SATDirectionRun.machine y))
def machine := SATDirectionChoice.select (branch false) (branch true)
  (localTest (SATLocalRead.tag SATLocalNode.u))
def cost (n : Nat) := 3*SATLocalRead.price n + SATDirectionRun.cost n

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d prev : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "u" => SATScatter.scatter v prev
local notation "s" => row x v p d prev
local notation "ans" => SATWitnessPending.all x e (SATWitnessChildren.child x (rows x v) prev i)

theorem lift {M : SATQueryTape.Proc} {a b : SATCanvas.Ink} {o : Int} {y : Bool} {c : Nat}
    (h : SATQueryLogic.Tests M o (SATLocalRead.home x a) y c)
    (E : SATRegisterTape.tape x a b SATPins.empty = s) :
    ∃ t ≤ c, Call (localTest M) o (tape empty (base s)) t y o (tape empty (base s)) := by
  obtain ⟨_,le,h⟩ := h
  rw [← E]
  exact ⟨_,le,SATDirectionTape.right _ (SATMatrixTape.working _
    (SATChildQueries.parent (SATQueryTape.stack x b SATPins.empty) h))⟩

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (len : prev.length = (rows x v).length)
    (o : Nat) (atO : SATSite.At x o (target x e).2) :
    let z := tape empty (base s)
    ∃ t ≤ cost B, Call machine o z t (SATWitnessLayers.update x e (rows x v) prev i) (-3) z := by
  have typed := TypeElimination.isType_of_mem ((SATBankLoop.invariant x reach).2.subset
    (List.getElem_mem (l := rows x v) i.isLt))
  have E := clean x p d u
  have tag := SATLocalRead.header (SATMembership.ink x p (SATSnapshot.bank u d))
    atO SATLocalNode.u rfl
  rw [show ((SATIntervals.payload (target x e).2).take 3 == SATLocalNode.u) = sign x e
    by cases e <;> rfl] at tag
  obtain ⟨hc,hg⟩ := SATDirectionLabels.call x e v p d i (SATSnapshot.bank u d) pos cur typed o atO
  obtain ⟨_,ha,a⟩ := lift x v p d prev tag E
  obtain ⟨_,hb,b⟩ := lift x v p d prev hc E
  obtain ⟨_,hf,f⟩ := lift x v p d prev hg E
  obtain ⟨_,hr,r⟩ := SATDirectionRun.call x e v p d prev i pos reach cur len o atO
  rw [SATDirectionRule.update x e _ i typed]
  have z := BooleanLink.call (· && ·) b (BooleanLink.call (· || ·) f r)
  cases e
  · exact ⟨_,by unfold cost; omega,SATDirectionChoice.yes _ _ a z⟩
  · exact ⟨_,by unfold cost; omega,SATDirectionChoice.no _ _ a z⟩

end ATL.Complexity.SATDirectionCell
