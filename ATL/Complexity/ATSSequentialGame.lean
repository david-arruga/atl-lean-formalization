import ATL.Complexity.ATSSequentialClock
import ATL.Complexity.ATSSNSATLink
import ATL.Complexity.ATSVerifierHistory
import ATL.Complexity.ATSSNSATPower

/-! MC-011. The same deterministic verifier is used at every level.
Only the control triples depend on the round. They expose exactly
the available part of the history to the verifier, so neither the
compiler nor the local witness can supply fictitious answers. -/
namespace ATL.Complexity.ATSSequential
open Encoding ATSVerifier ATSSNSAT
variable {n a : Nat} (M : Machine n a) (H p k : Nat) (w : Word)

def game := Link.game (formula M H (p+p+k) w) (History.slot n a H p k)

theorem one (r : Fin p) (z : Fin p → Bool) (fit : 2*w.length+1+(p+p+k) ≤ H) :
    Question (game M H p k w) r z ↔
      ∃ v : Word, v.length = k ∧ M.observe (input w z r v) H = some true :=
  (Link.question_iff ..).trans (History.projection M H p k w (present r) (earlier z r) fit)

variable {V : Language} {d : Nat} (dec : M.DecidesWithin V (fun i => (i+2)^d))
    (fit : 2*w.length+1+(p+p+k) ≤ H) (clock : (2*w.length+1+(p+p+k)+2)^d ≤ H)
include dec fit clock

theorem consistent : Consistent V w k (answer (game M H p k w)) :=
  fun r => (Link.answer_iff ..).trans (History.transfer M H p k w (present r)
    (earlier (answer (game M H p k w)) r) fit dec clock)

theorem sequential (h : 0 < p) :
    ATSSNSAT.Yes (game M H p k w) h ↔ Yes V w k h :=
  (final_iff h (consistent M H p k w dec fit clock)).symm

theorem target (h : 0 < p) :
    ATSOnWords.Holds (reduction (game M H p k w) h) ↔ Yes V w k h :=
  (last_word _ _).trans (sequential M H p k w dec fit clock h)

end ATL.Complexity.ATSSequential
