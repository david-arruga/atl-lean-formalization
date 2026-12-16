import ATL.Complexity.MenuSeparation

/-! A representation-sensitive upper bound. The encoded row lengths
serve only as a size measure. The driver consumes indexed tables. -/
namespace ATL.Complexity.MenuSize
open Encoding
variable {k p q : Nat}

theorem menu (d : Menus k) (is : List (Fin k)) :
    2*is.length ≤ (is.map fun i => (d i).val+1).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have := (d i).property
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem row (r : GameRow k p q) : p + 2*k + entries r.menus ≤ r.size := by
  have b := menu r.menus (List.finRange k)
  rw [List.length_finRange] at b
  have := Nat.le_mul_of_pos_right (entries r.menus) (indexWidth_pos q)
  unfold GameRow.size
  omega

variable (x : GameInput)
local notation "K" => x.players.val
local notation "Q" => x.states.val
local notation "P" => x.atoms.val
local notation "M" => x.game.transitionCount
local notation "N" => x.formula.decode.nodeCount

def rows := ((List.finRange Q).map fun s => (x.rows s).size).sum

theorem dense : Q*P+2*(Q*K)+M ≤ rows x := by
  rw [GameBounds.count_eq,rows]
  suffices ∀ ss : List (Fin Q),
      ss.length*P+2*(ss.length*K)+(ss.map fun s => entries (x.rows s).menus).sum ≤
      (ss.map fun s => (x.rows s).size).sum by
    simpa using this (List.finRange Q)
  intro ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have h := row (x.rows s)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem combined :
    Q*P+2*(Q*K)+M+3*N ≤ (encodeGame x).length := by
  have h := dense x
  have := nodes_le_payload x.formula (indexWidth P)
  unfold rows at h
  rw [encodeGame_length]
  omega

theorem clock :
    MenuClock.budget K Q M N ≤ 2*rows x+477*M*N := by
  have := dense x
  have := (MenuClock.upper x x.formula).1
  omega

theorem semantic (t : MenuBanks.Table) (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank)
    (s : Fin Q) :
    (MenuAnswer.run t (MenuSeparation.input x u ids bits out) (2*rows x+477*M*N)).map
      (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies x.formula.decode s :=
  MenuAnswer.semantic x t u ids bits out x.formula _ (clock x) s

end ATL.Complexity.MenuSize
