import ATL.Encoding.ArrivalCommonRestrictedWriter

/-! Count final profiles passed to the address function. This measure
excludes partial tuples, rank arithmetic, headers and physical writes. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted
variable (x : GameInput) (s : State x)

def work (a : Player x) (i : Act x s a) :=
  (fiber (x.rows s).menus a i).length

def sharedWork :=
  match choose x s with
  | none => 0
  | some a => work x s a ⟨0,x.game.moves_pos s a⟩

def menuWork (a : Player x) :=
  if x.game.moveCount s a = 1 then 0
  else ((List.finRange _).map (work x s a)).sum

def rowWork :=
  sharedWork x s + ((List.finRange x.players.val).map (menuWork x s)).sum

theorem shared_length : sharedWork x s = (common x s).length := by
  unfold sharedWork common
  cases choose x s <;> simp [work,cell]

theorem menu_length (a : Player x) : menuWork x s a = mass (inlineMenu x s a) := by
  unfold menuWork inlineMenu
  split
  · rfl
  · simp [mass,List.map_map,Function.comp_def,cell]; rfl

theorem exact_row : rowWork x s = stored (entry x s) := by
  rw [rowWork,shared_length,funext (menu_length x s),← build_eq]
  rfl

def total (g : Bare.Game) :=
  ((List.finRange g.states.val).map (rowWork (Bare.attach g))).sum

theorem exact_total (g : Bare.Game) : total g = memberships (compact g) := by
  rw [total,funext (exact_row (Bare.attach g))]
  rfl

theorem two_sided (g : Bare.Game) :
    let y := Bare.attach g
    y.game.transitionCount ≤ total g ∧ total g ≤ (width y + 1)*y.game.transitionCount := by
  rw [exact_total]
  exact ⟨profile_floor g,membership_budget g⟩

theorem diagonal_work (n : Nat) :
    let g := Wire.Pull.Project.Expand.Full.exampleGame (n+1)
    total g = 2*(n+2) ∧ (Bare.attach g).game.sharedCount = (n+2)^2 := by
  intro g
  rw [exact_total]
  exact ⟨(diagonal n).2.2.1,(diagonal n).2.2.2.1⟩

theorem gap (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧ C * total g < (Bare.attach g).game.sharedCount ∧
      ∀ s, write (Bare.bits g ++ s) = some (encode (compact g),s) := by
  let n := 2*C+cutoff
  let g := Wire.Pull.Project.Expand.Full.exampleGame (n+1)
  have size : N g = 5*(n+1)+11 := (diagonal n).1
  refine ⟨g,by omega,?_,write_eq g⟩
  rw [(diagonal_work n).1,(diagonal_work n).2,Nat.pow_two,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end ATL.Encoding.Listed.Forward.Common.Restricted
