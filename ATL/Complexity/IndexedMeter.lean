import ATL.Complexity.IndexedCost

/-! Any fixed positive instruction prices work. The multiplier is
chosen before the game, formula, scratch and all storage dimensions. -/
namespace ATL.Complexity.IndexedMeter
open WordPath IndexedCost

abbrev Prices := Kind → Nat

def rate (p : Prices) (k : Kind) := p k + 1

def ceiling (p : Prices) := 1+p .control+p .branch+p .arithmetic+
  p .multiply+p .read+p .write

theorem upper (p : Prices) (k : Kind) : rate p k ≤ ceiling p := by
  cases k <;> unfold rate ceiling <;> omega

variable {α : Type} (p : Prices) (a : Machine α) (kind : α → Kind)

def work : Nat → α → Nat
  | 0, _ => 0
  | n+1, z => rate p (kind z) + work n (a.tick z)

def cost (n : Nat) (z : α) := rate p .control + work p a kind n z + rate p .control

theorem sandwich (n : Nat) (z : α) :
    n ≤ work p a kind n z ∧ work p a kind n z ≤ ceiling p*n := by
  induction n generalizing z with
  | zero => simp [work]
  | succ n ih =>
    have h := ih (a.tick z)
    have l := upper p (kind z)
    have one : 0 < rate p (kind z) := Nat.succ_pos _
    rw [work,Nat.mul_succ]
    omega

theorem unit (n : Nat) (z : α) :
    cost (fun _ => 0) a kind n z = n+2 := by
  have h := sandwich (fun _ => 0) a kind n z
  simp only [ceiling,Nat.add_zero,Nat.one_mul] at h
  simp only [cost,rate]
  omega

theorem charged (n t C : Nat) (z : α) (pos : 0 < t) (h : n ≤ C*t) :
    cost p a kind n z ≤ ceiling p*(C+2)*t := by
  have l := (sandwich p a kind n z).2
  have i := upper p .control
  have e : cost p a kind n z ≤ ceiling p*(n+2) := by
    rw [cost,Nat.mul_add,Nat.mul_two]
    omega
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (by omega))

end ATL.Complexity.IndexedMeter
