import ATL.Encoding.ListedArithmeticBudget

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

/-- Least significant digit first. The solver-facing natural number is
used only in the specification of these register operations. -/
def number (v : Word) := value v.reverse

theorem cons_number (b : Bool) (u : Word) :
    number (b :: u) = 2*number u+b.toNat := by
  simp only [number,List.reverse_cons,snoc]

theorem nil_number : number [] = 0 := rfl

/-- Shift to higher positions and insert the next low digit.
The final carry records overflow beyond the fixed register. -/
def slide : Word → Bool → Word × Bool × Nat
  | [], b => ([],b,0)
  | a :: v, b =>
    let r := slide v a
    (b :: r.1,r.2.1,r.2.2+1)

theorem slide_size (v : Word) (b : Bool) :
    (slide v b).1.length = v.length ∧ (slide v b).2.2 = v.length := by
  induction v generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons a v ih => simp [slide,(ih a).1,(ih a).2]

theorem slide_value (v : Word) (b : Bool) :
    number (slide v b).1 + 2^v.length * (slide v b).2.1.toNat =
      2*number v+b.toNat := by
  induction v generalizing b with
  | nil => simp [slide,nil_number]
  | cons a v ih =>
    simp only [slide,cons_number,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    have h := ih a
    rw [Nat.mul_left_comm _ 2 _]
    omega

theorem slide_exact (v : Word) (b : Bool) (fit : 2*number v+b.toNat < 2^v.length) :
    (slide v b).2.1 = false ∧ number (slide v b).1 = 2*number v+b.toNat := by
  have e := slide_value v b
  cases h : (slide v b).2.1 <;> simp [h] at e ⊢ <;> omega

/-- Propagate a borrow only across low zero digits. -/
def predDigits : Word → Word × Bool × Nat
  | [] => ([],true,0)
  | true :: v => (false :: v,false,1)
  | false :: v =>
    let t := predDigits v
    (true :: t.1,t.2.1,t.2.2+1)

theorem pred_cost (v : Word) :
    (predDigits v).1.length = v.length ∧ (predDigits v).2.2 ≤ v.length := by
  induction v with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons b v ih => cases b <;> simp [predDigits,ih.1,ih.2]

theorem pred_value (v : Word) :
    ((predDigits v).2.1 = true ↔ number v = 0) ∧
    (0 < number v → number (predDigits v).1 = number v - 1) := by
  induction v with
  | nil => simp [nil_number,predDigits]
  | cons b v ih =>
    cases b
    · simp only [predDigits,cons_number,Bool.toNat_true,Bool.toNat_false,ih.1]
      have := ih.2
      omega
    · simp [predDigits,cons_number]

theorem split_low (v : Word) (b : Bool) :
    number (b :: v) / 2 = number v ∧ number (b :: v) % 2 = b.toNat := by
  rw [cons_number]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem step_refinement (q : Nat) (u v digits : Word) (b : Bool)
    (len : (u ++ b :: v).length = indexWidth q)
    (size : digits.length = indexWidth q) (rep : number digits = (accumulate u).number) :
    number (slide digits b).1 = (accumulate (u ++ [b])).number ∧
    (slide digits b).2.1 = false ∧ (slide digits b).2.2 = indexWidth q := by
  have fit : 2*number digits+b.toNat < 2^digits.length := by
    rw [size,rep]
    exact (prefix_width q u v b len).2.2
  obtain ⟨no,e⟩ := slide_exact _ _ fit
  rw [e,rep,append_bit]
  exact ⟨rfl,no,(slide_size ..).2.trans size⟩

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
