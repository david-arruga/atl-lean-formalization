import ATL.Encoding.ListedProjectExpandComparison

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

namespace Full

/-- B pays for the signature, locations and table entries. The extra
hypothesis controls the dictionary, including target identifier widths. -/
theorem priced (g : Bare.Game) (B : Nat)
    (units : Measure.units (Bare.attach g) ≤ B)
    (hd : g.players.val*(Bare.attach g).game.transitionCount*
      (3+indexWidth (Bare.table g).states.val) ≤ 4*B^2) :
    duration g ≤ 1232*B^3 := by
  let d := Bare.table g
  let x := Bare.attach g
  have h : d.states.val = g.states.val+x.game.transitionCount := Forward.states x
  have u : g.players.val+g.atoms.val+g.states.val+x.game.transitionCount ≤ B := units
  have hu : d.states.val ≤ B := by omega
  have hq : d.keys.val ≤ B := by change g.states.val ≤ _; omega
  have pos := Nat.lt_of_lt_of_le d.states.property hu
  have sq : B ≤ B^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have cube : B^2 ≤ B^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  have size : (dir (table d.dict)).length ≤
      g.states.val*(g.atoms.val+g.players.val)+g.players.val*x.game.transitionCount*
        (3+indexWidth d.states.val) := by
    simp only [dir,table,List.flatMap_map]
    exact Shared.dict_bound x
  have a := Nat.mul_le_mul (show g.states.val ≤ B by omega)
    (show g.atoms.val+g.players.val ≤ B by omega)
  rw [← Nat.pow_two] at a
  have z : (dir (table d.dict)).length ≤ 5*B^2 := by
    change g.players.val*x.game.transitionCount*(3+indexWidth d.states.val) ≤ _ at hd
    omega
  have f := setup_le d B hu hq
  have sig : d.players.val+d.atoms.val ≤ B := by
    change g.players.val+g.atoms.val ≤ _; omega
  have l : (keysOf d).length = d.states.val := by simp [keysOf]
  have b := fees_le d.dict (keysOf d) B hq
  have e := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq l) hu)
    (show 21*(dir (table d.dict)).length+24*B^2 ≤ 129*B^2 by omega)
  rw [Nat.mul_left_comm B 129,← Nat.pow_succ',show Nat.succ 2 = 3 from rfl] at e
  have t := Nat.le_trans (Gate.cubic x) (Nat.mul_le_mul_left 831 (Nat.pow_le_pow_left units 3))
  change Gate.time x+1+2*time d ≤ _
  unfold time
  omega

/-- Structural size when each joint choice pays for its k action
coordinates as well as a target. This changes the price only. -/
def coordinates (g : Bare.Game) :=
  Measure.units (Bare.attach g)+g.players.val*(Bare.attach g).game.transitionCount

theorem uniform (g : Bare.Game) : duration g ≤ 1232*(coordinates g)^3 := by
  let B := coordinates g
  let d := Bare.table g
  have size : Measure.units (Bare.attach g) ≤ B := Nat.le_add_right _ _
  have h : d.states.val = g.states.val+(Bare.attach g).game.transitionCount :=
    Forward.states (Bare.attach g)
  have u : g.players.val+g.atoms.val+g.states.val+(Bare.attach g).game.transitionCount ≤ B := size
  have pos := d.states.property
  have i := (Model.width_le d.states.val pos).1
  have k : g.players.val*(Bare.attach g).game.transitionCount ≤ B := Nat.le_add_left _ _
  apply priced g B size
  have t := Nat.mul_le_mul k (show 3+indexWidth d.states.val ≤ 4*B by omega)
  rw [Nat.mul_left_comm B 4,← Nat.pow_two] at t
  exact t

end Full

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
