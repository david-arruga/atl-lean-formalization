import ATL.Complexity.ATSStackOracle

/-! Composition and explicit step counts for fragments of oracle stack
programs. A path counts every submission, copy and control transition. -/
namespace ATL.Complexity.ATSStack.Oracle
open Encoding
variable {Q K A : Type} (P : Table Q K A) (O : Word → Bool)

def runFrom (x : State Q K A) : Nat → State Q K A
  | 0 => x
  | t+1 => tick P O (runFrom x t)

theorem runFrom_initial (w : Word) (t : Nat) :
    runFrom P O (initial P w) t = run P O w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,run,ih]

theorem runFrom_add (x : State Q K A) (t u : Nat) :
    runFrom P O x (t+u) = runFrom P O (runFrom P O x t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.add_succ,runFrom,runFrom,ih]

def Path (x : State Q K A) (t : Nat) (y : State Q K A) :=
  ∃ i ≤ t, runFrom P O x i = y

variable {P O} {x y z : State Q K A} {t u : Nat}

theorem Path.refl (x : State Q K A) : Path P O x 0 x := ⟨0,Nat.le_refl _,rfl⟩

theorem Path.step (h : tick P O x = y) : Path P O x 1 y := ⟨1,Nat.le_refl _,h⟩

theorem Path.trans (h : Path P O x t y) (g : Path P O y u z) : Path P O x (t+u) z := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,e⟩ := g
  exact ⟨_,Nat.add_le_add hi hj,by rw [runFrom_add,e]⟩

theorem Path.mono (h : Path P O x t y) (le : t ≤ u) : Path P O x u y := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨_,Nat.le_trans hi le,e⟩

end ATL.Complexity.ATSStack.Oracle
