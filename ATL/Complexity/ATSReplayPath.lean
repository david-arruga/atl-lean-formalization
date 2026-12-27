import ATL.Complexity.ATSStack

/-! Composition of stack program traces from arbitrary initial stacks.
A path bound includes every transition between the two displayed states. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K A : Type} (P : Program Q K A)
  {x y z : State Q K A} {t u : Nat}

def runFrom (x : State Q K A) : Nat → State Q K A
  | 0 => x
  | t+1 => P.tick (runFrom x t)

theorem runFrom_initial (w : List Bool) (t : Nat) :
    P.runFrom (P.initial w) t = P.run w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,run,ih]

theorem runFrom_add (x : State Q K A) (t u : Nat) :
    P.runFrom x (t+u) = P.runFrom (P.runFrom x t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.add_succ,runFrom,ih,runFrom]

theorem runFrom_step (x : State Q K A) (t : Nat) :
    P.runFrom x (t+1) = P.runFrom (P.tick x) t := by
  rw [Nat.add_comm t 1,runFrom_add]
  rfl

def Path (x : State Q K A) (bound : Nat) (y : State Q K A) :=
  ∃ t ≤ bound, P.runFrom x t = y

variable {P}

theorem Path.refl (x : State Q K A) : P.Path x 0 x := ⟨0,Nat.le_refl _,rfl⟩

theorem Path.step (h : P.tick x = y) : P.Path x 1 y := ⟨1,Nat.le_refl _,h⟩

theorem Path.trans (h : P.Path x t y) (g : P.Path y u z) : P.Path x (t+u) z := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,e⟩ := g
  exact ⟨_,Nat.add_le_add hi hj,by rw [runFrom_add,e]⟩

theorem Path.mono (h : P.Path x t y) (le : t ≤ u) : P.Path x u y := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨_,Nat.le_trans hi le,e⟩

end ATL.Complexity.ATSStack.Program
