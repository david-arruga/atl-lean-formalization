import ATL.Encoding.ArrivalMeasureLower

/-! The fixed-signature cubic is sharp for this control. The smaller
q²m expression fails even asymptotically on the same inputs. -/
namespace ATL.Encoding.Listed.Forward.Measure
theorem fixedSharp (n : Nat) :
    let x := one n
    (x.states.val+x.game.transitionCount)^3 ≤ 8*Engine.time x := by
  dsimp only
  rw [count]
  change (1+(n+1))^3 ≤ _
  apply Nat.le_trans (Nat.pow_le_pow_left (show 1+(n+1) ≤ 2*(n+1) by omega) 3)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (sharp n)

theorem stress (C N : Nat) :
    ∃ x : GameInput, x.players.val = 1 ∧ x.atoms.val = 1 ∧ x.states.val = 1 ∧
      N < x.game.transitionCount ∧
      C*x.states.val^2*x.game.transitionCount < 2*Engine.time x := by
  let n := C+N
  refine ⟨one n,rfl,rfl,rfl,?_,?_⟩
  · rw [count]; unfold n; omega
  · rw [count]
    change C*1*(n+1) < _
    have a : C < (n+1)^2 := by
      have g := Nat.le_mul_of_pos_right (n+1) (Nat.succ_pos n)
      rw [Nat.pow_two]
      exact Nat.lt_of_lt_of_le (by unfold n; omega) g
    have f := Nat.mul_lt_mul_of_pos_right a (Nat.succ_pos n)
    rw [← Nat.pow_succ] at f
    rw [Nat.mul_one]
    exact Nat.lt_of_lt_of_le f (Nat.le_trans (sharp n) (by omega))

def single (k p : Nat) : GameInput where
  players := ⟨k+1,by omega⟩
  states := ⟨1,by decide⟩
  atoms := ⟨p+1,by omega⟩
  start := 0
  rows _ := {
    labels := Vector.replicate _ true
    menus := fun _ => ⟨1,by decide⟩
    next := fun _ => 0 }
  formula := .atom ⟨0,Nat.succ_pos p⟩

theorem singleCount (k p : Nat) : (single k p).game.transitionCount = 1 := by
  have g (a : Nat) (d : Menus a) (h : ∀ i, (d i).val = 1) : entries d = 1 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [entries,h,ih (tailMenus d) (fun i => h i.succ)]
  rw [GameBounds.count_eq]
  change ((List.finRange 1).map _).sum = _
  rw [List.finRange_succ]
  exact g _ _ (fun _ => rfl)

theorem signature (T : Nat) :
    ∀ x ∈ [single T 0,single 0 T], x.states.val + x.game.transitionCount = 2 ∧
      T < Engine.time x := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rw [singleCount] <;> refine ⟨rfl,?_⟩ <;>
    unfold Engine.time Engine.through Engine.setup Pilot.time Pilot.price <;>
    simp only [single] <;> omega

end ATL.Encoding.Listed.Forward.Measure
