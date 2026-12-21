import ATL.Encoding.ListedProjectExpandPrices

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

theorem bound (d : Bare.Table) (B C : Nat) (hu : d.states.val ≤ B) (hq : d.keys.val ≤ B)
    (sig : d.players.val+d.atoms.val ≤ C)
    (hd : (dir (table d.dict)).length ≤ 5*(C*B^2)) :
    time d ≤ 200*(C*B^3) := by
  have pos := Nat.lt_of_lt_of_le d.states.property hu
  have pc := d.players.property
  have a := setup_le d B hu hq
  have l : (keysOf d).length = d.states.val := by simp [keysOf]
  have sq : 0 < B^2 := Nat.pow_pos pos
  have f : B^2 ≤ C*B^2 := Nat.le_mul_of_pos_left _ (by omega)
  have g : C ≤ C*B^2 := Nat.le_mul_of_pos_right _ sq
  have j : C*B^2 ≤ C*B^3 := by
    rw [Nat.pow_succ B 2,← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ pos
  have b := fees_le d.dict (keysOf d) B hq
  have e := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq l) hu)
    (show 21*(dir (table d.dict)).length+24*B^2 ≤ 129*(C*B^2) by omega)
  rw [Nat.mul_left_comm B 129,Nat.mul_left_comm B C,← Nat.pow_succ',show Nat.succ 2 = 3 from rfl] at e
  unfold time
  omega

theorem dictionary (g : Bare.Game) (C : Nat) (sig : g.players.val+g.atoms.val ≤ C) :
    let d := Bare.table g
    (dir (table d.dict)).length ≤ 5*(C*d.states.val^2) := by
  intro d
  let x := Bare.attach g
  let B := (Forward.output x).states.val
  have h : B = x.states.val+x.game.transitionCount := Forward.states x
  have pos : 0 < B := (Forward.output x).states.property
  have size : (dir (table d.dict)).length ≤
      x.states.val*(x.atoms.val+x.players.val)+x.players.val*x.game.transitionCount*(3+indexWidth B) := by
    simp only [dir,table,List.flatMap_map]
    exact Shared.dict_bound x
  have s : x.players.val+x.atoms.val ≤ C := sig
  have i := (Model.width_le B pos).1
  have a := Nat.mul_le_mul (show x.states.val ≤ B by omega)
    (show x.atoms.val+x.players.val ≤ C by omega)
  rw [Nat.mul_comm B C] at a
  have b := Nat.mul_le_mul (Nat.mul_le_mul (show x.players.val ≤ C by omega)
    (show x.game.transitionCount ≤ B by omega)) (show 3+indexWidth B ≤ 4*B by omega)
  rw [Nat.mul_left_comm (C*B) 4,Nat.mul_assoc C,← Nat.pow_two] at b
  have c : C*B ≤ C*B^2 := by
    rw [Nat.pow_two,← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ pos
  change _ ≤ 5*(C*B^2)
  omega

theorem cubic (g : Bare.Game) (K P : Nat) (hk : g.players.val ≤ K) (hp : g.atoms.val ≤ P) :
    time (Bare.table g) ≤
      200*((K+P)*(g.states.val+(Bare.attach g).game.transitionCount)^3) := by
  let x := Bare.attach g
  let d := Bare.table g
  have h : d.states.val = g.states.val+x.game.transitionCount := Forward.states x
  have b : d.keys.val ≤ d.states.val := by rw [h]; exact Nat.le_add_right _ _
  have s := Nat.add_le_add hk hp
  rw [← h]
  exact bound d _ _ (Nat.le_refl _) b s (dictionary g _ s)

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
