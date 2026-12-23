import ATL.Encoding.RelationStackGroup

/-! Loop over all rows. A present delimiter is a real input symbol.
The test for an empty stream is sound at row boundaries because
the player count is positive and the mask has the advertised width. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Group MenuControl Validation

variable {R : Type} {k p q : Nat}

def moreMenus (v : Column SweepLane) := (v (.inl 1)).isSome

def batchStage (next : R) := looping (rowStage ()) moreMenus next

variable (next : R) (m : Word)

def batchSteps (rs : List (GameRow k p q)) := (rs.map fun r => rowSteps m r+1).sum+1

theorem batch_run (rs : List (GameRow k p q)) (d o : Word) (hk : 0 < k)
    (hm : m.length = k) :
    Transfer (batchStage next) (.inl ())
      (rowBank m (rs.flatMap Streams.menu) (Numeral.unary (rs.flatMap Numeral.targets) ++ d) o)
      (batchSteps m rs) next (rowBank m [] d (Gather.push (Rows.output m rs) o)) := by
  induction rs generalizing o with
  | nil => exact loop_exit _ _ _ rfl
  | cons r rs ih =>
    let l := rs.flatMap Streams.menu
    let v := Numeral.unary (rs.flatMap Numeral.targets) ++ d
    have e : Numeral.unary ((r::rs).flatMap Numeral.targets) =
        destinations (lines r) ++ Numeral.unary (rs.flatMap Numeral.targets) := by
      rw [paired,List.flatMap_cons,Numeral.unary,List.flatMap_append]
      rfl
    have g := one_row () m l v o r hm
    have h := ih (Gather.push (Rows.written m r) o)
    have live : moreMenus (column (rowBank m (input r.menus ++ l) (destinations (lines r) ++ v) o) 0) =
        true := by
      have le := RowMachine.players r.menus
      cases z : input r.menus with
      | nil => rw [z] at le; simp at le; omega
      | cons => rfl
    rw [e,List.append_assoc,Rows.output,List.flatMap_cons,List.flatMap_cons,Gather.push_append]
    rw [show batchSteps m (r::rs) = rowSteps m r+batchSteps m rs+1 by
      rw [batchSteps,List.map_cons,List.sum_cons,batchSteps]; omega]
    exact loop_step _ _ _ live g h

theorem batch_time (rs : List (GameRow k p q)) :
    2*batchSteps m rs = Rows.elapsed m rs+13*rs.length+2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have t := one_row_time m r
    unfold batchSteps Rows.elapsed at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    omega

def gameSteps (x : Bare.Game) := batchSteps m (Streams.rows x)

theorem game_run (x : Bare.Game) (hm : m.length = x.players.val) :
    Transfer (batchStage next) (.inl ())
      (rowBank m (Streams.menus x) (Numeral.unary (Numeral.tape x)) [])
      (gameSteps m x) next (rowBank m [] [] (Rows.bits m x).reverse) := by
  have g := batch_run next m (Streams.rows x) [] [] x.players.property hm
  simp only [Gather.push,List.append_nil] at g
  exact g

theorem game_time (x : Bare.Game) :
    2*gameSteps m x = Rows.ticks m x+13*x.states.val+1 := by
  rw [gameSteps,batch_time,Rows.ticks,show (Streams.rows x).length = x.states.val by
    simp [Streams.rows]]
  omega

def gameBudget (N : Nat) := Rows.budget N+13*N+1

theorem game_bound (x : Bare.Game) (hm : m.length = x.players.val)
    (N : Nat) (size : (Bare.bits x).length ≤ N) : 2*gameSteps m x ≤ gameBudget N := by
  have a := Rows.bound m x hm N size
  have b := Streams.split x
  rw [game_time,gameBudget]
  omega

variable {u v : Block.Positive} (X : Board u v q) (mask : Fin u.val → Bool)

def groupSteps := gameSteps (Group.mask mask) (Consumer.image (Relation.source X))

theorem board_run :
    Transfer (batchStage next) (.inl ())
      (rowBank (Group.mask mask) (Streams.menus (Consumer.image (Relation.source X)))
        (Numeral.unary (Numeral.tape (Consumer.image (Relation.source X)))) [])
      (groupSteps X mask) next
      (rowBank (Group.mask mask) [] [] (Rows.menus (table X mask)).reverse) := by
  have hm : (Group.mask mask).length = (Consumer.image (Relation.source X)).players.val := by
    simp [Group.mask]; rfl
  have g := game_run next (Group.mask mask) (Consumer.image (Relation.source X)) hm
  erw [Rows.table_eq X mask] at g
  exact g

theorem board_bound (ok : Valid X) (N : Nat)
    (h : 2*Wire.Pull.Project.Model.time (Relation.source X) ≤ N) :
    2*groupSteps X mask ≤ gameBudget N := by
  have hm : (Group.mask mask).length = (Consumer.image (Relation.source X)).players.val := by
    simp [Group.mask]; rfl
  exact game_bound _ _ hm N (Nat.le_trans (Unpack.emitted _ ok) (by omega))

end ATL.Encoding.Listed.Relation.StackSweep
