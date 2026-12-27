import ATL.Complexity.ATSReplayWiring

/-! Composition with exact output stacks. A time upper bound on the first
program may overshoot its first halt. The joined program transfers control
at the first halt, so prefix simulation is a bounded path. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K R J A : Type} (P : Program Q K A) (D : Program R J A)
  (go : Q → Bool) (wire : J → Option K)

theorem join_first (x : State Q K A) (t : Nat) :
    (P.join D go wire).Path (before R wire x) t (before R wire (P.runFrom x t)) := by
  induction t with
  | zero => exact Path.refl _
  | succ t ih =>
    rw [runFrom]
    cases h : P.answer (P.runFrom x t).control with
    | none => exact ih.trans (Path.step (join_left P D go wire _ h))
    | some b =>
      rw [show P.tick (P.runFrom x t) = P.runFrom x t by rw [tick,h]]
      exact ih.mono (Nat.le_succ _)

theorem join_second (s : Stacks K A) (y : State R J A) (t : Nat) :
    (P.join D go wire).runFrom (after Q s y) t = after Q s (D.runFrom y t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,runFrom,ih,join_right]

theorem join_path {x y : State Q K A} {t : Nat} (h : P.Path x t y) :
    (P.join D go wire).Path (before R wire x) t (before R wire y) := by
  obtain ⟨i,le,rfl⟩ := h
  exact (join_first P D go wire x i).mono le

theorem join_continue {x y : State Q K A} {z : State R J A} {t u : Nat}
    (h : P.Path x t y) (ok : P.answer y.control = some true) (next : go y.control = true)
    (tail : D.Path (enter D wire y.stacks) u z) :
    (P.join D go wire).Path (before R wire x) (t+1+u) (after Q y.stacks z) := by
  refine ((join_path P D go wire h).trans (Path.step (join_enter P D go wire y ok next))).trans ?_
  obtain ⟨j,l,rfl⟩ := tail
  exact ⟨j,l,join_second ..⟩

/-- Some output tracks may be empty and others may be duplicate copies. -/
theorem enter_before (x : State R J A) {U I : Type} (F : Program U I A)
    (next : R → Bool) (link : I → Option J) (s : Stacks K A)
    (e : enter D wire s = x) :
    enter (D.join F next link) (mirror link none wire) s = before U link x := by
  subst x
  simp only [enter,join,before]
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr j =>
    simp only [mirror,route,Sum.elim_inr]
    cases link j <;> rfl

end ATL.Complexity.ATSStack.Program
