import ATL.Complexity.ImplicitBoolean

/-! One Boolean column per action number. Each player's largest
selected legal index wins, with position zero as default. The
decoder is onto and every bit string denotes a legal action. -/
namespace ATL.Complexity.Implicit.Bank
open Encoding Guarded Boolean
variable {k : Nat} (d : Menus k)

def count := (Listed.choices d+1)*k

def player (a : Fin (count d)) : Fin k :=
  ⟨a.val%k,Nat.mod_lt _ (by
    have := a.isLt
    unfold count at this
    by_cases h : k = 0
    · simp [h] at this
    · omega)⟩

def addr (i : Fin k) (v : Nat) : Fin (count d) :=
  ⟨min v (Listed.choices d)*k+i.val,by
    have t := Nat.mul_le_mul_right k (Nat.min_le_right v (Listed.choices d))
    unfold count
    rw [Nat.succ_mul]
    omega⟩

theorem player_addr (i : Fin k) (v : Nat) : player d (addr d i v) = i := by
  apply Fin.ext
  simp only [player,addr,Nat.add_comm _ i.val,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]

theorem local_bound (i : Fin k) : (d i).val ≤ Listed.choices d :=
  local_le (fun a => (d a).val) i

def pick (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then n else pick f n

theorem lt (f : Nat → Bool) {n : Nat} (h : 0 < n) : pick f n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pick]
    cases n with
    | zero => simp [pick]
    | succ n => have := ih (by omega); split <;> omega

def joint (v : Assignment (count d)) : Joint d :=
  fun i => ⟨pick (fun j => v (addr d i j)) (d i).val,lt _ (d i).property⟩

def assign (x : Joint d) : Assignment (count d) :=
  fun a => a.val/k == (x (player d a)).val

theorem bit (x : Joint d) (i : Fin k) {j : Nat} (h : j < (d i).val) :
    assign d x (addr d i j) = (j == (x i).val) := by
  rw [assign,player_addr]
  have z := local_bound d i
  simp only [addr,Nat.min_eq_left (show j ≤ Listed.choices d by omega),Nat.add_comm _ i.val,
    Nat.add_mul_div_right _ _ (show 0 < k from Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem single (f : Nat → Bool) (x n : Nat) (l : x < n)
    (e : ∀ i, i < n → f i = (i == x)) : pick f n = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pick,e n (by omega)]
    by_cases h : n = x
    · simp [h]
    · simp [h,ih (by omega) (fun i a => e i (by omega))]

theorem onto (x : Joint d) : joint d (assign d x) = x := by
  funext i
  apply Fin.ext
  exact single _ _ _ (x i).isLt (fun _ a => bit d x i a)

def mask (c : Assignment k) : Assignment (count d) := fun a => c (player d a)

theorem mixed (c : Assignment k) (x y : Assignment (count d)) :
    joint d (fun i => if mask d c i then x i else y i) = merge c (joint d x) (joint d y) := by
  funext i
  cases h : c i <;> simp [joint,mask,player_addr,merge,h]

end ATL.Complexity.Implicit.Bank
