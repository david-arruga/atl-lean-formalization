import ATL.Complexity.ATSVerifierFamilyLengths

/-! Composition for the bounded-length projection. One CNF combines
all lengths before passing through the common three-literal converter
and the listed-game writer. The accepting length is not an input. -/
namespace ATL.Complexity.ATSVerifier.Family.Bounded
open Encoding ATSClauses ATSOnWords
variable {n a : Nat} (M : Machine n a)

def gameWord (H p : Nat) (w : Word) : Emit.Tape :=
  let v := generateAll M H p w
  Emit.extra (v.cost+2) (ATSRecount.fromCNF v.out)

theorem represents (H p : Nat) (w : Word) (fit : 2*w.length+1+p ≤ H) :
    Represents (gameWord M H p w).out (Witness M H p w) :=
  by
    dsimp only [gameWord,Emit.extra]
    exact (ATSRecount.fromCNF_correct (generateAll M H p w).out).iff (generate_iff M H p w fit)

theorem paid_dimensions (H p : Nat) (w : Word) :
    let v := generateAll M H p w
    (gameWord M H p w).cost = v.cost+2 +
      ((CNF.toGame v.out).cost + ATSRecount.dimensionsFee v.out) := by
  dsimp only [gameWord,Emit.extra]
  rw [ATSRecount.fromCNF_cost]

theorem budget_scale (c b : Nat) (hb : 1 ≤ b) :
    gameBudget (c*b) ≤ gameBudget c * b^3 := by
  have t : b ≤ b^3 := Nat.le_self_pow (by decide) _
  have g : 2*(c*b)+1 ≤ (2*c+1)*b := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  unfold gameBudget
  rw [Nat.add_mul,Nat.mul_assoc 65536,← Nat.mul_pow]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 3))
  rw [Nat.add_mul,← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ t)
    (Nat.le_mul_of_pos_right _ (by omega))

theorem game_cost (H p : Nat) (w : Word) (fit : 2*w.length+1+p ≤ H) :
    (gameWord M H p w).cost ≤ gameBudget (multiplier n a) * (H+1)^9 := by
  obtain ⟨v,c,t⟩ := summary M H p w fit
  have b := ATSRecount.fromCNF_dimensions _ _ v c
  have k := budget_scale (multiplier n a) ((H+1)^3) (Nat.one_le_pow _ _ (by omega))
  rw [← Nat.pow_mul] at k
  apply Nat.le_trans _ k
  dsimp only [gameWord,Emit.extra,gameBudget]
  omega

def write (k j : Nat) (w : Word) : Emit.Tape :=
  let t := prepare k j w
  Emit.extra t.cost (gameWord M t.out.2 t.out.1 w)

def coefficient (n a k j : Nat) :=
  (4*(k+j)+20) + gameBudget (multiplier n a) * 512

def language (k j : Nat) : Language :=
  fun w => Witness M ((w.length+2)^j) ((w.length+2)^k) w

theorem write_bound (k j : Nat) (w : Word) (fit : Fits k j w.length) :
    (write M k j w).cost ≤ coefficient n a k j * (w.length+2)^(j*9) := by
  simp only [write,prepare_eq]
  rw [coefficient,Nat.add_mul]
  refine Nat.add_le_add (setup_bound _ _ _ _ fit (by decide)) ?_
  rw [Nat.pow_mul]
  exact Nat.le_trans (game_cost M _ _ w fit)
    (scale _ _ 9 (Nat.pow_pos (by omega)))

theorem transfer (k j : Nat) (w : Word) (fit : Fits k j w.length) :
    let t := write M k j w
    Promised t.out ∧ (Pre t.out ↔ language M k j w) ∧
    (Holds t.out ↔ language M k j w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ coefficient n a k j * (w.length+2)^(j*9) := by
  have g : Represents (write M k j w).out (language M k j w) := by
    simp only [write,prepare_eq,Emit.extra,language]
    exact represents M ((w.length+2)^j) ((w.length+2)^k) w fit
  exact ⟨g.1,g.pre,g.2,(write M k j w).paid,write_bound M k j w fit⟩

end ATL.Complexity.ATSVerifier.Family.Bounded
