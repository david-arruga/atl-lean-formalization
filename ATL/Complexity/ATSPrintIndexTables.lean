import ATL.Complexity.ATSPrintIndexTargets
import ATL.Complexity.ATSPrintIndexDirectory
import ATL.Complexity.ATSClauseEmit
import ATL.Complexity.ATSSNSATEmit

/-! Instantiation for the two listed reductions. The bounds on each
menu and proposal follow from the action and retention lemmas, so
the reader need not be supplied with any new bounds. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding Frame

namespace Clauses
open ATSClauses
variable {m n : Nat} (x : Instance m n) (i : ATSClauses.S n)

theorem fits : Fits (ATSClauses.row x i) (8*n+1) (n+2) := by
  intro a
  change ((actions n (name a)).map fun v =>
    (list x (decode i) (name a) v).map encode).length ≤ n+2 ∧ _
  constructor
  · rw [List.length_map]
    cases name a with
    | none => change (List.finRange n).length ≤ n+2; rw [List.length_finRange]; omega
    | some => exact Nat.le_add_left _ _
  · intro l mem
    change l ∈ (actions n (name a)).map (fun v =>
      (list x (decode i) (name a) v).map encode) at mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    rw [← Emit.members_out]
    apply Nat.le_trans (Emit.members_bound ..).2
    unfold Emit.visits
    split <;> omega

theorem row_out :
    Writes rowProgram rowPorts (rowBase (states n).length) (rowInput (ATSClauses.row x i))
      (Emit.writeRow x (i,decode i)).out
      (rowTime (players m).length 1 (states n).length (8*n+1) (n+2)) := by
  rw [Emit.writeRow_out]
  exact row _ _ (fits x i)

theorem table_out :
    Writes tableProgram tablePorts (tableBase (states n).length) (tableInput (ATSClauses.row x))
      (Emit.tableBits x).out
      (tableTime (players m).length 1 (states n).length (8*n+1) (n+2)) := by
  rw [Emit.table_out]
  exact table _ (by decide : 0 < 1) (fits x)

end Clauses

namespace Sequential
open ATSSNSAT
variable {m n p : Nat} (x : Instance m n p) (i : Emit.Place n p)

theorem fits : Fits ((directory x).row i) ((8*n+3)*p) (n+p+2) := by
  intro a
  let s := (directory x).points.decode i
  let j := (directory x).agents.decode a
  constructor
  · change ((actions n j).map fun v => (list x s j v).map (directory x).points.encode).length ≤ _
    rw [List.length_map]
    exact actions_bound n j
  · intro l mem
    change l ∈ (actions n j).map (fun v =>
      (list x s j v).map (directory x).points.encode) at mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    rw [← Emit.selected_out]
    exact (Emit.selected_bound ..).1

theorem row_out :
    Writes rowProgram rowPorts (rowBase (states n p).length) (rowInput ((directory x).row i))
      (Emit.row x ((directory x).points.decode i)).out
      (rowTime (players m p).length 2 (states n p).length ((8*n+3)*p) (n+p+2)) := by
  rw [Emit.row_out]
  exact row _ _ (fits x i)

theorem table_out :
    Writes tableProgram tablePorts (tableBase (states n p).length) (tableInput (directory x).row)
      (Emit.rows x).out
      (tableTime (players m p).length 2 (states n p).length ((8*n+3)*p) (n+p+2)) := by
  rw [Emit.rows_out]
  exact table _ (by decide : 0 < 2) (fits x)

end Sequential
end ATL.Complexity.ATSPrintIndex
