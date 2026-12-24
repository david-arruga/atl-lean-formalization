import ATL.Encoding.ArrivalCommonRadixCompilerLimits

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
open RadixRow

/-- Each remaining positive factor traverses at least the running product.
The gap computation starts that loop at arity minus one for every action. -/
theorem productFloor (rs : List Nat) (v : Nat) (h : 0 < rs.prod) :
    rs.length*v ≤ Product.cost rs v := by
  induction rs generalizing v with
  | nil => simp [Product.cost]
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have p := Nat.pos_of_mul_pos_right h
    have q := Nat.pos_of_mul_pos_left h
    have g := Nat.le_trans (Nat.mul_le_mul_left rs.length (Nat.le_mul_of_pos_left v p))
      (ih (r*v) q)
    rw [List.length_cons,Nat.succ_mul,Product.cost,Product.unitCost]
    omega

variable (x : GameInput) (s : State x) (a : Player x)
def burden := (x.players.val - (a.val+1))*(x.game.moveCount s a - 1)

theorem gapFloor (i : Act x s a) :
    burden x s a ≤ cost (.cell (request x s a i)) := by
  let z := Setup.args x s a i
  have pos : 0 < z.post.prod := by
    change 0 < ((Setup.radices (x.rows s).menus).drop (a.val+1)).prod
    rw [(Setup.split (x.rows s).menus a).2]
    exact (Stride.products _ _).2
  have g := productFloor z.post z.other pos
  have e : z.post.length * z.other = burden x s a := by
    simp only [z,Setup.args,List.length_drop,Setup.arity]
    rfl
  rw [e] at g
  change _ ≤ loading z + Setup.steps z + clearing (Setup.target z)
  rw [Setup.steps,Setup.prepare,Setup.Args.work]
  unfold Product.time
  simp only [Product.cost,Nat.mul_one]
  omega

theorem actionFloor (l : List (Act x s a)) :
    l.length*burden x s a ≤
    RadixRow.total (l.map fun i => .cell (request x s a i)) := by
  induction l with
  | nil => simp [RadixRow.total]
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons]
    exact Nat.add_le_add (gapFloor x s a i) ih

theorem totalAppend (l r : List Command) :
    RadixRow.total (l ++ r) = RadixRow.total l + RadixRow.total r := by
  simp [RadixRow.total]

theorem menuFloor (h : x.game.moveCount s a ≠ 1) :
    x.game.moveCount s a*burden x s a ≤ RadixRow.total (RadixRow.menu x s a) := by
  rw [RadixRow.menu,if_neg h,totalAppend]
  have g := actionFloor x s a (List.finRange _)
  rw [List.length_finRange] at g
  exact Nat.le_trans g (Nat.le_add_left _ _)

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
