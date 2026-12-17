import ATL.Complexity.SATDirectionVisit

/-! A complete visit to one digit profile on a prepared witness bank. -/
namespace ATL.Complexity.SATDirectionProfile
open Encoding SATDirectionMark SATDirectionTape SATDirectionVisit SATWitnessPort
open SATAdapterVisit SATSlotCoverage SATRegisterAddress SATLive SATBankTape
open DecisionLink TypeElimination.Voting

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d prev : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "u" => SATScatter.scatter v prev

def row := SATChildView.clean (atRow x p u d)
def answer (ds : List Nat) := !SATWitnessTrigger.hit x e ds ||
  SATWitnessChildren.child x (rows x v) prev i ds

theorem clean (w : Word) :
    SATRegisterTape.tape x (SATMembership.ink x p (SATSnapshot.bank w d))
      (SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits w))
      SATPins.empty = SATChildView.clean (atRow x p w d) := by
  rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
  exact SATChildView.blank x p w d

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (len : prev.length = (rows x v).length)
    {j : Index x} {l : Nat} {g : Bool} (addr : Address x j l g)
    (eq : (slots x.tree)[j.val] = target x e) (k : Nat) (lt : k < (m+m+1)^x.players) :
    let s := tape (mark l (sign x e)) (lifted
      (SATProfileWorkspace.atIndex (row x v p d prev) x.players (m+m) k))
    ∃ t ≤ SATDirectionVisit.cost B, Call SATDirectionVisit.visitor 0 s t
      (answer x e v prev i (SATProfileStrip.code (m+m) x.players k)) 0 s := by
  have h := direction x e k (SATMembership.ink x p (SATSnapshot.bank u d))
    (SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits u))
    pos addr eq
  rw [clean] at h
  obtain ⟨_,le,q⟩ := h
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have view : lifted (SATProfileWorkspace.atIndex (row x v p d prev) x.players (m+m) k) =
      SATMatrixTape.board (SATAdapterPorts.store x k) (row x v p d prev) :=
    SATAdapterBridge.size_board _ _
  dsimp only
  rw [view]
  obtain ⟨_,ht,z⟩ := route x (b := SATWitnessChildren.child x (rows x v) prev i
      (SATProfileStrip.code (m+m) x.players k)) q (fun _ => by
        obtain ⟨_,hc,c⟩ := SATWitnessScan.call x v p d prev i k pos reach cur len hm lt
        exact ⟨_,hc,SATDirectionTape.right _ c⟩) (advance _ _ _)
  exact ⟨_,by unfold SATDirectionVisit.cost; omega,z⟩

end ATL.Complexity.SATDirectionProfile
