import ATL.Complexity.SATSizeArgument

/-! Prepare the complete profile interface from a pair of rows.
The result starts at zero. Cleanup returns to the row delimiter. -/
namespace ATL.Complexity.SATSizePrepare
open Encoding SATSizeLayout SATSizeArgument SATSizeTrack SATProfileRepeat
open DecisionLink DecisionSeq TypeElimination.Voting

def blank := packArgs (SATProfileAppend.ready []) (SATProfileAppend.ready [])
def prepare := follow (machine true) (follow (machine false) enter)
def cleanup := follow back (follow (erase false) (erase true))
def cost (n : Nat) := SATSizeArgument.clock n+SATSizeArgument.clock n+3
def release (n : Nat) := 4+(4*n+14+(4*n+14))

theorem empty : blank = fun _ => .blank := by
  funext i
  have e : SATProfileAppend.ready [] i = .blank := by
    simp [SATProfileAppend.ready,TapeView.tape]
    cases i.toNat <;> simp
  simp only [blank,packArgs,TrackProduct.tape,e]
  rfl

variable (x : FormulaInput) (a b : SATCanvas.Ink)
local notation "B" => List.length (encodeFormula x)
local notation "s" => SATRegisterTape.tape x a b SATPins.empty
local notation "m" => List.length (slots x.tree)

def initial := board s blank
def ready := SATProfileWorkspace.start s x.players (m+m)

theorem build :
    ∃ t ≤ cost B, Call prepare (-3) (initial x a b) t true 0 (ready x a b) := by
  obtain ⟨_,ht,p⟩ := SATSizeArgument.call x a b true (SATProfileAppend.ready [])
  obtain ⟨_,hu,q⟩ := SATSizeArgument.call x a b false (arg x.players 0)
  exact ⟨_,by unfold cost; omega,pass p (pass q (jump _ _))⟩

theorem clear :
    ∃ t ≤ release B, Call cleanup 0 (ready x a b) t true (-3) (initial x a b) := by
  obtain ⟨_,ht,p⟩ := SATSizeArgument.clear x a b false (arg x.players 0)
  obtain ⟨_,hu,q⟩ := SATSizeArgument.clear x a b true (SATProfileAppend.ready [])
  exact ⟨_,by unfold release; omega,
    pass (rewind x a b SATPins.empty (SATProfileBuild.input x.players (m+m))) (pass p q)⟩

end ATL.Complexity.SATSizePrepare
