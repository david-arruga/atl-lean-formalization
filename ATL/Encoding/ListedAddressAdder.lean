import ATL.Encoding.ListedDirectoryImage
import ATL.Encoding.ListedCachedBudget

namespace ATL.Encoding.Listed.Wire.Pull.Directory

open Arithmetic

def digit (a b c : Bool) : Bool × Bool :=
  (xor (xor a b) c,(a && b) || (c && (a || b)))

theorem digit_spec (a b c : Bool) :
    (digit a b c).1.toNat + 2*(digit a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Ripple one carry across equal-width little-endian addresses.
A mismatched pair raises the overflow flag. -/
def ripple : Word → Word → Bool → Word × Bool × Nat
  | [], [], c => ([],c,0)
  | a :: u, b :: v, c =>
    let d := digit a b c
    let r := ripple u v d.2
    (d.1 :: r.1,r.2.1,r.2.2+1)
  | _, _, _ => ([],true,0)

theorem ripple_spec (u v : Word) (c : Bool) (eq : u.length = v.length) :
    let r := ripple u v c
    r.1.length = u.length ∧ r.2.2 = u.length ∧
    number r.1 + 2^u.length*r.2.1.toNat = number u + number v + c.toNat := by
  induction u generalizing v c with
  | nil => cases v <;> simp_all [ripple,nil_number]
  | cons a u ih =>
    cases v with
    | nil => simp at eq
    | cons b v =>
      obtain ⟨len,vis,e⟩ := ih v (digit a b c).2 (by simpa using eq)
      have := digit_spec a b c
      simp only [ripple,List.length_cons,len,vis,cons_number,Nat.pow_succ,Nat.mul_assoc]
      rw [Nat.mul_left_comm _ 2 _]
      exact ⟨trivial,trivial,by omega⟩

def addr (n a b : Nat) := ripple (prepare n a) (prepare n b) false

theorem address_ok (n a b : Nat) (h : a+b < 2^n) :
    addr n a b = (prepare n (a+b),false,n) := by
  have ea : number (prepare n a) = a := prepare_value n a (by omega)
  have eb : number (prepare n b) = b := prepare_value n b (by omega)
  obtain ⟨len,vis,e⟩ := ripple_spec (prepare n a) (prepare n b) false (by simp [prepare_size])
  rw [ea,eb,prepare_size,Bool.toNat_false,Nat.add_zero] at e
  rw [prepare_size] at len vis
  change number (addr n a b).1 + 2^n*(addr n a b).2.1.toNat = a+b at e
  have no : (addr n a b).2.1 = false := by
    cases t : (addr n a b).2.1
    · rfl
    · simp [t] at e; omega
  simp only [no,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at e
  apply Prod.ext _ (Prod.ext no vis)
  apply List.reverse_inj.mp
  apply ATL.Complexity.IndexOrder.unique
  · rw [List.length_reverse,List.length_reverse,prepare_size]; exact len
  · exact e.trans (prepare_value n _ h).symm

def bits (size : Nat) := indexWidth (size+1)

theorem fits_end (size : Nat) : size < 2^bits size := indexWidth_fits (size+1)

theorem safe (size a b : Nat) (h : a+b ≤ size) :
    addr (bits size) a b = (prepare (bits size) (a+b),false,bits size) :=
  address_ok _ _ _ (Nat.lt_of_le_of_lt h (fits_end size))

end ATL.Encoding.Listed.Wire.Pull.Directory
