import ATL.Complexity.SATDirectionTarget

/-! From a temporal occurrence to the complete direction test.
The sign is a finite branch parameter. All scratch is blank at exit. -/
namespace ATL.Complexity.SATDirectionRun
open Encoding SATDirectionMark SATDirectionTape SATDirectionProfile SATWitnessPort
open SATSlotCoverage SATRegisterAddress SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting
open SATDirectionAll (base)

def locate := main (SATMatrixTape.work SATDirectionSource.machine)
def install (y : Bool) := follow locate (follow (field (write (.input y))) back)
def cleanup := follow jump (follow (BooleanLink.machine (fun _ _ => true)
  (field seek) (field (write .blank))) back)
def machine (y : Bool) := follow (install y)
  (BooleanLink.machine (fun y _ => y) SATDirectionAll.machine cleanup)
def cost (n : Nat) := SATDirectionSource.cost n + SATDirectionAll.cost n + 3*n+14

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d prev : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "u" => SATScatter.scatter v prev
local notation "s" => row x v p d prev
local notation "ans" => SATWitnessPending.all x e (SATWitnessChildren.child x (rows x v) prev i)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (len : prev.length = (rows x v).length)
    (o : Nat) (atO : SATSite.At x o (target x e).2) :
    let z := tape empty (base s)
    ∃ t ≤ cost B, Call (machine (sign x e)) o z t ans (-3) z := by
  let a := SATMembership.ink x p (SATSnapshot.bank u d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits u)
  have E : SATRegisterTape.tape x a b SATPins.empty = s := clean x p d u
  obtain ⟨j,eq,key⟩ := SATDirectionTarget.index x e o atO
  obtain ⟨_,ht,l,g,addr,path⟩ := SATDirectionSource.call x a b o pos
    (SATDirectionTarget.legal x e o atO).1 j key
  rw [E] at path
  let r := mark l (sign x e)
  have enter := SATDirectionTape.right empty (SATMatrixTape.working SATMatrixLayout.zero path)
  have rewindAt (w : Tape 0) : Call back l (tape w (base s)) (l+4) true (-3)
      (tape w (base s)) := by
    rw [← E]
    exact rewind w _ x a b l addr.inside
  have setup := pass enter (pass (left (base s) (put l (sign x e))) (rewindAt r))
  obtain ⟨_,hu,z⟩ := SATDirectionAll.call x e v p d prev i pos reach cur len addr eq
  have finish := pass (advance r SATMatrixLayout.zero s)
    (pass (BooleanLink.call (fun _ _ => true) (left (base s) (find l (sign x e)))
      (left (base s) (clear l (sign x e)))) (rewindAt empty))
  have := addr.inside
  exact ⟨_,by unfold cost; omega,pass setup (BooleanLink.call (fun y _ => y) z finish)⟩

end ATL.Complexity.SATDirectionRun
