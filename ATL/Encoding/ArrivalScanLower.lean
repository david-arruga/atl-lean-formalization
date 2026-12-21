import ATL.Encoding.ArrivalPreparedEndpoint
import ATL.Encoding.ArrivalSeparation

/-! A lower bound specific to the framed scan schedule. Every player
has at least one proposal and every unary profile has k terminators. -/
namespace ATL.Encoding.Listed.Forward.Tape
open Slices Tags Wire.Pull.Header
variable {k p : Nat}

theorem payload (d : Menus k) : k * entries d ≤ ActionBits.size (ActionBits.store d) := by
  have one (j : Joint d) : k ≤ (ActionBits.pack (Wire.Pull.Path.encodeJoint j)).length := by
    rw [ActionBits.length]
    apply Nat.le_trans (Nat.le_of_eq (Wire.Pull.Path.size j).symm)
    generalize Wire.Pull.Path.encodeJoint j = js
    induction js with
    | nil => exact Nat.le_refl _
    | cons a js ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  rw [ActionBits.store,Wire.Pull.Path.order,ActionBits.size,List.map_map,List.map_map,
    ← fullProfiles_length]
  generalize fullProfiles d = js
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (one j) ih

theorem row_lower (u b : Nat) (r : Part k p) (h : b+entries r.menus ≤ u) :
    k^2 * entries r.menus ≤ (render u (build b) r).visits := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have cost := (metrics u b _ fit).2.2
  rw [render_eq _ _ _ h]
  dsimp only
  rw [cost,Nat.pow_two,Nat.mul_assoc]
  have := payload r.menus
  exact Nat.mul_le_mul (Wire.Pull.Radix.positive_sizes _) (by omega)

theorem lower (u b : Nat) (rs : List (Part k p)) (h : b+volume rs ≤ u) :
    k^2 * volume rs ≤ (directory u (build b) rs).visits := by
  induction rs generalizing b with
  | nil => simp [volume]
  | cons r rs ih =>
    have v : volume (r::rs) = entries r.menus + volume rs := rfl
    rw [v] at h
    rw [v,Nat.mul_add,directory]
    simp only [next]
    exact Nat.add_le_add (row_lower _ _ _ (by omega)) (ih _ (by omega))

theorem visits (x : GameInput) :
    x.players.val^2 * x.game.transitionCount ≤ (Generate.report (encodeGame x)).1.2.2 := by
  have v : volume (parts x) = x.game.transitionCount := by
    simp only [volume,parts,List.map_map,Function.comp_def,strip,GameBounds.count_eq]
  rw [Generate.erase,report,parse_eq,decodeGame_encode,← v]
  exact lower _ _ _ (Nat.le_refl _)

theorem diagonal (n : Nat) :
    let w := encodeGame (Diagonal.game n)
    w.length^3 ≤ 15^3 * (Generate.report w).1.2.2 := by
  have h := visits (Diagonal.game n)
  rw [Diagonal.count] at h
  change (n+1)^2 * (n+1) ≤ _ at h
  dsimp only
  rw [Diagonal.input]
  apply Nat.le_trans (Nat.pow_le_pow_left (show 5*n+15 ≤ 15*(n+1) by omega) 3)
  rw [Nat.mul_pow,Nat.pow_succ (n+1) 2]
  exact Nat.mul_le_mul_left _ h

end ATL.Encoding.Listed.Forward.Tape
