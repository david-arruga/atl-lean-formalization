import ATL.Complexity.SATDirectionLoop

/-! Extract the sizes from the row, quantify over all profiles and
erase the workspace on success or early failure. -/
namespace ATL.Complexity.SATDirectionAll
open Encoding SATDirectionMark SATDirectionTape SATDirectionProfile SATWitnessPort
open SATSlotCoverage SATRegisterAddress SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting
open SATAdapterVisit (promote promote_call lifted)

def machine := follow (main (promote SATSizePrepare.prepare))
  (BooleanLink.machine (fun y _ => y) SATDirectionLoop.run (main (promote SATSizePrepare.cleanup)))
def cost (n : Nat) := SATSizeClock.budget n (SATDirectionVisit.cost n)
def base (s : SATMatrixTape.Row) := SATMatrixTape.board SATMatrixLayout.zero s

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d prev : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "u" => SATScatter.scatter v prev
local notation "s" => row x v p d prev
local notation "ans" => SATWitnessPending.all x e (SATWitnessChildren.child x (rows x v) prev i)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (len : prev.length = (rows x v).length)
    {j : Index x} {l : Nat} {g : Bool} (addr : Address x j l g)
    (eq : (slots x.tree)[j.val] = target x e) :
    let z := tape (mark l (sign x e)) (base s)
    ∃ t ≤ cost B, Call machine (-3) z t ans (-3) z := by
  let a := SATMembership.ink x p (SATSnapshot.bank u d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits u)
  let r := mark l (sign x e)
  obtain ⟨_,ht,h⟩ := SATSizePrepare.build x a b
  obtain ⟨_,hu,q⟩ := SATDirectionLoop.call r s (m+m) x.players
    (SATDirectionVisit.cost B) (answer x e v prev i)
    (fun k lt => SATDirectionProfile.call x e v p d prev i pos reach cur len addr eq k lt)
  obtain ⟨_,hv,z⟩ := SATSizePrepare.clear x a b
  have E : SATRegisterTape.tape x a b SATPins.empty = s := clean x p d u
  rw [SATSizePrepare.initial,SATSizePrepare.ready,E,SATSizePrepare.empty] at h z
  have path := pass (SATDirectionTape.right r (promote_call h))
    (BooleanLink.call (fun y _ => y) q (SATDirectionTape.right r (promote_call z)))
  have a0 : lifted (SATSizeLayout.board s (fun _ => .blank)) = base s := by
    rw [lifted,SATAdapterBridge.size_board,SATAdapterBridge.blank,base]
  rw [a0] at path
  exact ⟨_,Nat.le_trans (Nat.add_le_add ht (Nat.add_le_add hu hv))
    (SATSizeClock.bound ((SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩) _),path⟩

end ATL.Complexity.SATDirectionAll
