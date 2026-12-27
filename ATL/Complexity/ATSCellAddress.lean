import ATL.Complexity.ATSCellSkip

/-! The schedule uses the residual bit length as a decreasing key
for syntax. Each key reserves all iterations and all states.
The first position tests illegality. The last reads the root. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed

def base (w : Word) := w.length+2
def span (w : Word) := (base w)^4
def slot (b m j i : Nat) := (m*b+j)*b+i+1
def layer (b r : Nat) := (r-1)/b
def remaining (b r : Nat) := layer b r / b
def iteration (b r : Nat) := layer b r % b
def state (b r : Nat) := (r-1)%b

theorem digits {b i : Nat} (u : Nat) (h : i < b) :
    (u*b+i)/b = u ∧ (u*b+i)%b = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt h,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem unpack {b j i : Nat} (m : Nat) (a : j < b) (h : i < b) :
    remaining b (slot b m j i) = m ∧ iteration b (slot b m j i) = j ∧
    state b (slot b m j i) = i := by
  simp only [remaining,iteration,layer,state,slot,Nat.add_sub_cancel,
    (digits (m*b+j) h).1,(digits (m*b+j) h).2,(digits m a).1,(digits m a).2,and_self]

theorem monoDigit {a b d i : Nat} (h : a < b) (g : i < d) : a*d+i < b*d := by
  have t := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at t
  omega

theorem earlierChild {b m n j i : Nat} (k t : Nat) (l : m < n) (a : j < b) (e : i < b) :
    slot b m j i < slot b n k t := by
  have u := monoDigit l a
  have v := monoDigit (show m*b+j < n*b+k by omega) e
  unfold slot
  omega

theorem earlierRound {b j k i : Nat} (m t : Nat) (h : j < k) (g : i < b) :
    slot b m j i < slot b m k t := by
  have u := monoDigit (show m*b+j < m*b+k by omega) g
  unfold slot
  omega

theorem space {w : Word} {m j i : Nat} (l : m < base w) (a : j < base w) (e : i < base w) :
    slot (base w) m j i < span w - 1 := by
  have t := monoDigit (monoDigit l a) e
  have g : 2 ≤ base w := by unfold base; omega
  have h := Nat.mul_le_mul_left ((base w)^3) g
  have v : 2^3 ≤ (base w)^3 := Nat.pow_le_pow_left g 3
  rw [Nat.pow_succ (base w) 2,Nat.pow_two] at v
  unfold span slot
  rw [Nat.pow_succ _ 3]
  rw [Nat.pow_succ _ 2,Nat.pow_two] at h ⊢
  omega

def wire (s : Source) := Wire.encode s
def rad (s : Source) := base (wire s)
def width (s : Source) := s.states.val
def size (s : Source) := (putTree s.formula []).length

theorem width_lt (s : Source) : width s < rad s := by
  have t := ATSQuery.row_budget s s.start
  unfold width rad base wire
  omega

theorem size_lt (s : Source) : size s < rad s := by
  unfold size rad base wire Wire.encode
  rw [List.length_append]
  omega

end ATL.Complexity.ATSCell
