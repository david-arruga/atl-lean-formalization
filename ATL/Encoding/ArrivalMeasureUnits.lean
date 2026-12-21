import ATL.Encoding.ArrivalEngineTranslation

/-! A structural measure for the promised source model. The query stays
under the row segment throughout. No charge for reading it is assumed. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

def units (x : GameInput) :=
  x.players.val + x.atoms.val + x.states.val + x.game.transitionCount

theorem arities (d : Menus k) : choices d + 1 ≤ k + entries d := by
  induction k with
  | zero => simp [choices,entries]
  | succ k ih =>
    have step : choices d = choices (tailMenus d) + (d 0).val := by
      simp [choices,List.finRange_succ,List.map_map,tailMenus,Function.comp_def,Nat.add_comm]
    have a := (d 0).property
    have b := entries_pos (tailMenus d)
    have h := ih (tailMenus d)
    have := Nat.le_mul_of_pos_right (entries (tailMenus d)) a
    have e := Nat.mul_le_mul_right ((d 0).val-1) b
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at e
    rw [step,entries]
    omega

theorem widths (x : GameInput) :
    indexWidth x.states.val ≤ units x ∧ indexWidth (Prime.total x) ≤ units x := by
  have a : x.states.val < Prime.total x := Ticket.start x
  have b : Prime.total x ≤ units x := by rw [Prime.total,capacity_eq,states,units]; omega
  have := Nat.log2_le_self (Prime.total x-1)
  have := Nat.log2_le_self (x.states.val-1)
  unfold indexWidth
  omega

theorem volume (x : GameInput) : Tags.volume (parts x) = x.game.transitionCount := by
  simp only [Tags.volume,parts,List.map_map,Function.comp_def,strip,GameBounds.count_eq]

theorem scale (x : GameInput) :
    let B := units x
    x.players.val+1 ≤ B ∧ x.states.val ≤ B ∧ x.game.transitionCount ≤ B ∧
    Prime.total x ≤ B ∧ B ≤ B^2 ∧ B^2 ≤ B^3 := by
  have pos : 0 < units x := by unfold units; have := x.states.property; omega
  have a : units x ≤ units x^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ pos
  have b : units x^2 ≤ units x^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  simp only [Prime.total,capacity_eq,states]
  unfold units at *
  have := x.states.property
  omega

theorem localChoices (x : GameInput) (s : State x) :
    choices (x.rows s).menus ≤ units x := by
  have h := arities (x.rows s).menus
  have a := GameBounds.one_le_sum (List.finRange x.states.val)
    (fun j => entries (x.rows j).menus) (List.mem_finRange s)
  rw [← GameBounds.count_eq] at a
  unfold units
  omega

end ATL.Encoding.Listed.Forward.Measure
