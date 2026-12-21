import ATL.Encoding.ArrivalWriter

/-! The unary menus already in the game word pay for every dictionary
scan. Count even repeated construction of the profile lists. -/
namespace ATL.Encoding.Listed.Forward.Direct
variable (x : GameInput)

theorem choices_fit (s : State x) :
    choices (row x s).menus ≤ (encodeGame x).length := by
  have h : choices (row x s).menus ≤ (x.rows s).size := by
    unfold GameRow.size
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    apply GameBounds.sum_mono
    intro a
    rw [arity]
    exact Nat.le_succ _
  have g := GameBounds.one_le_sum _ (fun t => (x.rows t).size) (List.mem_finRange s)
  rw [encodeGame_length]
  omega

theorem tests_le : tests x ≤ (encodeGame x).length * x.game.transitionCount := by
  rw [tests,GameBounds.count_eq]
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,exact_tests]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (choices_fit x s)) ih

theorem square : tests x ≤ (encodeGame x).length^2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (tests_le x)
    (Nat.mul_le_mul_left _ (GameBounds.decoded (decodeGame_encode x)).transitions)

def prepare (s : State x) := ProfileCost.build (x.game.moveCount s)
  (fun a => List.finRange (x.game.moveCount s a))

theorem prepare_eq (s : State x) : (prepare x s).1 = fullProfiles (x.rows s).menus :=
  ProfileCost.erase _ _

theorem prepare_le (s : State x) :
    (prepare x s).2 ≤ (x.players.val+1)*entries (x.rows s).menus := by
  rw [← GameBounds.product_eq]
  exact (ProfileCost.bound _ _ (x.game.moves_pos s)
    (fun a => Nat.le_of_eq (List.length_finRange))).2

/-- Charge one construction for the reference directory and one per
proposal, even if an implementation caches the profiles across a row. -/
def generated := ((List.finRange x.states.val).map fun s =>
  (1 + choices (row x s).menus)*(prepare x s).2).sum

theorem generate_le :
    generated x ≤ (x.players.val+1)*(x.game.transitionCount + tests x) := by
  rw [generated,tests,GameBounds.count_eq]
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,exact_tests]
    rw [Nat.add_add_add_comm (entries _),Nat.mul_add (x.players.val+1)]
    apply Nat.add_le_add _ ih
    apply Nat.le_trans (Nat.mul_le_mul_left _ (prepare_le x s))
    rw [Nat.mul_left_comm, Nat.add_mul 1, Nat.one_mul]
    exact Nat.le_refl _

theorem generate_cube : generated x ≤ 2*(encodeGame x).length^3 := by
  have j := GameBounds.joint x
  have f := (GameBounds.decoded (decodeGame_encode x)).transitions
  have sq : (encodeGame x).length ≤ (encodeGame x).length^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  apply Nat.le_trans (generate_le x)
  rw [Nat.pow_succ _ 2,Nat.mul_comm _ (encodeGame x).length, Nat.mul_left_comm 2]
  exact Nat.mul_le_mul (by omega) (by have := square x; omega)

end ATL.Encoding.Listed.Forward.Direct
