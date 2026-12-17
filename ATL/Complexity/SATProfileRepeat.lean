import ATL.Complexity.SATProfileAppend

/-! A one-digit counter of capacity n executes an action exactly n
times. Its last overflow restores the unary size argument. -/
namespace ATL.Complexity.SATProfileRepeat
open SATProfileStrip TrackProduct DecisionLink DecisionSeq DecisionCycle

def arg (n i : Nat) := frame [] [] n (code n 1 i)
def bind {a : Nat} (s : Tape a) (n i : Nat) := joinTape (plain a 1) s (arg n i)
def clock (n c : Nat) := (n+1)*(2*n+9+c)

variable {a q : Nat} (M : Machine q (size a 1))
def machine := loop (stop (size a 1) true)
  (follow (lift (plain a 1) SATProfileCarry.machine) M)

variable (s : Nat → Tape a) (n c : Nat)
def Steps := ∀ j < n, ∀ i, ∃ t ≤ c,
  Call M 0 (bind (s j) n i) t true 0 (bind (s (j+1)) n i)

theorem run (h : Steps M s n c) (k j : Nat) (eq : j+k = n) :
    ∃ t, t+1 ≤ (k+1)*(2*n+9+c) ∧
      Call (machine M) 0 (bind (s j) n j) t true 0 (bind (s n) n 0) := by
  induction k generalizing j with
  | zero | succ k ih =>
    have lt : j < (n+1)^1 := by rw [Nat.pow_one]; omega
    obtain ⟨_,ht,p⟩ := SATProfileCounter.call [] [] n 1 j lt
    rw [Nat.one_mul] at ht
    rw [Nat.pow_one] at p
    have u := TrackProduct.call (plain a 1) (s j) p
    first
    | have e : j = n := by omega
      subst j
      have wrap : code n 1 (n+1) = code n 1 0 := by simpa using SATProfileStep.wrap n 1
      rw [decide_eq_false (Nat.lt_irrefl _),wrap] at u
      exact ⟨_,by omega,done (stopped _ _ true) (fail M u)⟩
    | rw [decide_eq_true (by omega : j+1 < n+1)] at u
      obtain ⟨_,hv,q⟩ := h j (by omega) (j+1)
      obtain ⟨_,hw,path⟩ := ih (j+1) (by omega)
      rw [Nat.succ_mul (k+1)]
      exact ⟨_,by omega,again (stopped _ _ true) (pass u q) path⟩

theorem call (h : Steps M s n c) :
    ∃ t ≤ clock n c, Call (machine M) 0 (bind (s 0) n 0) t true 0 (bind (s n) n 0) := by
  obtain ⟨_,ht,p⟩ := run M s n c h n 0 (by omega)
  exact ⟨_,by unfold clock; omega,p⟩

end ATL.Complexity.SATProfileRepeat
