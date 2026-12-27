import ATL.Complexity.ATSOraclePadding
import ATL.Complexity.ATSOracleHistory
import ATL.Complexity.ATSOracleBalance

/-! MC-011 candidate. An explicit deterministic replay verifier
without oracle calls. Verify only the current reply after following
the supplied prefix, including prefixes inconsistent with SAT. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a) (d : Nat)

def verify (u : Word) : Bool :=
  match decode (d+1) u with
  | none => false
  | some h => checkReply h.cert ((controller T (clock d)).poll
      (cursor T (clock d) h.word h.answers h.index.val))

def language : Language := fun u => verify T d u = true

theorem verify_input (w : Word) (v : Fin ((w.length+2)^(d+1)) → Bool)
    (r : Fin ((w.length+2)^(d+1))) (z : Word) :
    verify T d (ATSSequential.input w v r z) =
      checkReply z ((controller T (clock d)).poll (cursor T (clock d) w v r.val)) := by
  rw [verify,decode_input]
  have e : cursor T (clock d) w (ATSSequential.earlier v r) r.val =
      cursor T (clock d) w v r.val := by
    apply causal
    intro t h
    exact if_pos h
  dsimp only
  rw [e]

variable (O : Word → Bool) (sat : ATSService.Exact O)
include sat

theorem checks :
    Checks (controller T (clock d)) O (language T d) (d+1) d := by
  intro w v r
  simp only [language,verify_input]
  change respond _ O (cursor T (clock d) w v r.val) = true ↔ _
  unfold respond
  cases e : (controller T (clock d)).poll (cursor T (clock d) w v r.val) with
  | halt b => exact terminal_reply b _
  | ask q f =>
    exact (sat q).trans (padded q _ (query_length T (clock d) w v r.val e))

theorem reduction_via_replay {L : Language}
    (h : DecidesWithin T O L d) (v : InP (language T d))
    (writer : ATSMachineTransfer.SequentialWriter) :
    HardWriter.Reduces L ATSOnWords.Holds :=
  reduction T O h (checks T d O sat) v writer

end ATL.Complexity.ATSOracleTape
