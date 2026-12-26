import ATL.Complexity.ATSVerifierFamily

/-! Project a language decided by one of the project's deterministic
polynomial-time machines. Its clock is measured on the entire paired
input. The selected horizon covers that clock even on the empty word. -/
namespace ATL.Complexity.ATSVerifier.Family
open Encoding ATSClauses ATSOnWords
variable {n a : Nat} {M : Machine n a} {V : Language} {d : Nat}

def pair (w z : Word) := putHeader w.length (w ++ z)

def projection (V : Language) (k : Nat) : Language :=
  fun w => ∃ z : Word, z.length = (w.length+2)^k ∧ V (pair w z)

def exponent (k d : Nat) := (k+2)*(d+1)

theorem paired_bound (k N : Nat) :
    2*N+1+(N+2)^k+2 ≤ (N+2)^(k+2) := by
  rw [Nat.pow_add,Nat.pow_two]
  have h : 1 ≤ (N+2)^k := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_right (2*N+3) h
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at this ⊢
  omega

theorem admissible (k d N : Nat) : Fits k (exponent k d) N := by
  unfold Fits exponent
  rw [Nat.pow_mul]
  have h := paired_bound k N
  exact Nat.le_trans (by omega : 2*N+1+(N+2)^k ≤ (N+2)^(k+2))
    (Nat.le_self_pow (Nat.succ_ne_zero d) _)

theorem clock (k d : Nat) (w z : Word) (h : z.length ≤ (w.length+2)^k) :
    ((pair w z).length+2)^d ≤ (w.length+2)^(exponent k d) := by
  have b := paired_bound k w.length
  rw [pair,putHeader_length,List.length_append,exponent,Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : _ ≤ (w.length+2)^(k+2)) d)
    (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.le_succ d))

theorem language_iff (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (k : Nat) (w : Word) :
    language M k (exponent k d) w ↔ projection V k w := by
  constructor
  · rintro ⟨z,l,h⟩
    exact ⟨z,l,(dec.accepts _ (clock k d w z (Nat.le_of_eq l))).mp h⟩
  · rintro ⟨z,l,h⟩
    exact ⟨z,l,(dec.accepts _ (clock k d w z (Nat.le_of_eq l))).mpr h⟩

/-- An explicit coefficient and degree for any chosen decider. -/
theorem project (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (k : Nat) (w : Word) :
    let j := exponent k d
    let t := write M k j w
    Promised t.out ∧ (Pre t.out ↔ projection V k w) ∧ (Holds t.out ↔ projection V k w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ coefficient n a k j * (w.length+2)^(j*6) := by
  obtain ⟨ok,h,e,b,c⟩ := transfer M k _ w (admissible k d _)
  exact ⟨ok,h.trans (language_iff dec k w),e.trans (language_iff dec k w),b,c⟩

theorem uniform (h : InP V) (k : Nat) :
    ∃ (n a : Nat) (M : Machine n a) (j r : Nat), ∀ w : Word,
      let t := write M k j w
      Promised t.out ∧ (Pre t.out ↔ projection V k w) ∧ (Holds t.out ↔ projection V k w) ∧
      t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r := by
  obtain ⟨d,n,a,M,dec⟩ := h
  let j := exponent k d
  refine ⟨n,a,M,j,coefficient n a k j + j*6,fun w => ?_⟩
  obtain ⟨ok,p,e,b,c⟩ := project dec k w
  exact ⟨ok,p,e,b,Nat.le_trans c (absorb_coefficient ..)⟩

end ATL.Complexity.ATSVerifier.Family
