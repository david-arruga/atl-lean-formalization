import ATL.Complexity.MenuTrace

/-! The volume used by the scheduler comes from stored row lengths.
Every source index is processed once, regardless of its active count. -/
namespace ATL.Complexity.MenuSetup
open Encoding SharedTable WordPath MenuController
variable (x : GameInput)
local notation "K" => x.players.val
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "D" => dense x
variable (t : MenuBanks.Table)

def time {k q p : Nat} (d : Dense k q p) := MenuTrace.time d (List.finRange q)+1

theorem bounds {k q p : Nat} (d : Dense k q p) :
    q*(4*k+6)+1 ≤ time d ∧ time d ≤ q*(7*k+6)+1 := by
  have := MenuTrace.bounds d (List.finRange q)
  rw [List.length_finRange] at this
  unfold time
  omega

theorem path :
    Path (machine D) (M+K) (.load 0 0 t) (time D) (.done M (prepared D t Q)) := by
  have sm := DenseArena.states x.game
  have p := MenuTrace.rows D t (B := M+K) (by omega) (by omega)
    (by intro s i
        simp only [dense,Vector.getElem_ofFn,Fin.eta]
        exact Nat.le_trans (DenseSetup.radix _ _)
          (Nat.le_trans (GameBounds.local_entries x s) (by omega)))
    (List.finRange Q) 0 0 (by rw [DenseSetup.total]; omega) (by simp) (by simp)
  rw [empty,DenseSetup.total,Nat.zero_add] at p
  exact p

theorem correct (clock : Nat) (room : Q*(7*K+6)+1 ≤ clock) :
    execute (machine D) clock (.load 0 0 t) = .done M (prepared D t Q) :=
  stops (path x t) rfl (Nat.le_trans (bounds D).2 room)

theorem row (i : Fin Q) :
    prepared D t Q i.val = MenuBanks.overlay (t i.val)
      (EndpointDirectory.pack (spec x)).dirs[i.val] := by
  simp [prepared,i.isLt,DenseMachine.row,EndpointDirectory.pack,spec,
    ← DirectoryScan.eq,DirectoryScan.compile]

theorem outside (j : Nat) (h : Q ≤ j) :
    prepared D t Q j = t j := by simp [prepared,Nat.not_lt_of_le h]

end ATL.Complexity.MenuSetup
