import ATL.Complexity.SATAdapterOwner

/-! Enter from an active source with only the profile present.
Prepare and release the guard board on either Boolean answer. -/
namespace ATL.Complexity.SATAdapterGuard
open Encoding SATAdapterTracks SATAdapterTape SATRegisterAddress SATSlotCoverage
open SATProfileStrip DecisionLink DecisionSeq TypeElimination.Voting

def init := visit .firstEnd SATAdapterBoot.beginArgs
def clear := follow (owner SATAdapterMask.erase) SATAdapterBoot.finishArgs
def evaluate (sign : Bool) := visit .firstEnd
  (BooleanLink.machine (fun y _ => y) (SATGuardMachine.test sign).2 clear)
def machine (sign : Bool) : Test := ⟨_,follow init (follow SATAdapterRanks.machine
  (follow SATAdapterOwner.machine (evaluate sign)))⟩
def cost (n : Nat) := 2*n+48 + (SATAdapterRanks.cost n +
  (SATAdapterOwner.cost n + (1000*(n+5)^4+12*n+51)))

variable (x : FormulaInput) (a b : SATCanvas.Ink) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "ds" => code (m+m) x.players k
local notation "s" => frame [] [] (m+m) ds
local notation "T" => SATRegisterTape.tape x a b SATPins.empty

def profile := SATAdapterBoot.bare s

theorem release (j : Index x) :
    ∃ t ≤ 10*B+35, Call clear 0 (SATGuardContract.board x j k) t true 0 (profile x k) := by
  let w := (ownerOf x.tree j).toList
  have p := SATAdapterTracks.mask s w m j.val (SATAdapterMask.clear w)
  obtain ⟨_,ht,q⟩ := SATAdapterBoot.erase s m j.val
  have := capacity x
  have := SATSizeProbe.fits x true
  have e : w.length = SATSizeProbe.count x true := by simp [w,SATSizeProbe.count]
  exact ⟨_,by omega,pass p q⟩

theorem call (pos : 0 < x.players) {i : Nat} {j : Index x} {g : Bool}
    (h : Address x j i g) (sign : Bool) :
    ∃ t ≤ cost B, Call (machine sign).2 i (board (profile x k) T) t
      (SATProfileGuard.guards x ds g i sign) i (board (profile x k) T) := by
  obtain ⟨_,ht,p⟩ := around x a b (k := .firstEnd) SATPins.empty rfl i h.inside
    (SATAdapterBoot.init s)
  obtain ⟨_,hu,q⟩ := SATAdapterRanks.call x a b s h
  obtain ⟨_,hv,r⟩ := SATAdapterOwner.call x a b s m j.val h
  obtain ⟨_,hw,w⟩ := SATGuardContract.call x pos j k i g sign h
  obtain ⟨_,hz,z⟩ := release x k j
  obtain ⟨_,hf,f⟩ := around x a b (k := .firstEnd) SATPins.empty rfl i h.inside
    (BooleanLink.call (fun y _ => y) w z)
  exact ⟨_,by unfold cost; omega,pass p (pass q (pass r f))⟩

theorem active (pos : 0 < x.players) (g : Bool) (i : Nat)
    (hit : SATSlotSite.active x i g = true) (sign : Bool) :
    ∃ t ≤ cost B, Call (machine sign).2 i (board (profile x k) T) t
      (SATProfileGuard.guards x ds g i sign) i (board (profile x k) T) := by
  obtain ⟨j,e⟩ := present x i g hit
  obtain ⟨_,le⟩ := SATLocate.bounds x i (SATSlotSite.marked x i (SATSlotSite.legal x i g hit).1)
  exact call x a b k pos (j := j) ⟨by omega,hit,e⟩ sign

end ATL.Complexity.SATAdapterGuard
