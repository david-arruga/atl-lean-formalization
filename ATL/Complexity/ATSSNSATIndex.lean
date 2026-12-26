import ATL.Complexity.ATSDirectoryTruth
import ATL.Complexity.ATSSNSATProposals

/-! A concrete ordinal enumeration of the sequential satisfiability
game. The initial point and query will be added to the same rows. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p)

def directory : ATSDirectory (system x) (players m p).length (states n p).length where
  agents := Numbering.ofList (players m p) all_players (players_nodup m p)
  points := Numbering.ofList (states n p) all_states (states_nodup n p)
  labels := label x
  label _ _ := Iff.rfl
  moves _ := actions n
  covers _ := all_actions
  dest := list x
  permits := list_iff x

theorem players_pos (m p : Nat) : 0 < (players m p).length := by
  rw [players_length]
  omega

theorem valid (s : Fin (states n p).length) : ((directory x).row s).Valid :=
  (directory x).valid s

end ATL.Complexity.ATSSNSAT
