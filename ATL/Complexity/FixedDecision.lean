import ATL.Complexity.FixedReject

/-! Uniform in the word, with the player count fixed in finite control. -/
namespace ATL.Complexity.FixedDecision
open Encoding FixedGuard FixedReject DecisionLink DecisionSeq InputCursor

def language (r : Nat) : Language := fun w => fixedSAT r w = true
def machine (r : Nat) := follow (scan _ r) SATFullDecision.machine
def cost (r n : Nat) := 2*r+1 + 2^(364*(n+2)^2)

theorem call {n a : Nat} {M : Machine n a} {w : Word} {t : Nat} {b : Bool}
    (h : M.FirstHalt w t b) :
    Call M 0 (Machine.initialTape w) t b (M.run w t).head (M.run w t).tape :=
  ⟨_,TickPath.from_run M w t h.2,h.1⟩

theorem decision (r : Nat) : (machine r).DecidesWithin (language r) (cost r) := by
  intro w
  unfold machine cost language
  rw [guard]
  by_cases m : Matches r w
  · obtain ⟨t,lt,b,h,ok⟩ := SATFullDecision.exponential w
    have read : ∀ a, Call (scan a r) 0 (Machine.initialTape w) (2*r+1) true 0
        (Machine.initialTape w) := by
      obtain ⟨rest,rfl⟩ := m
      exact fun a => success r (start a _)
    exact ⟨_,Nat.add_le_add_left lt _,b,(initial (pass (read _) (call h))).1,
      ok.trans (and_iff_right m).symm⟩
  · obtain ⟨t,le,j,run⟩ := failure r (start _ w) m
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,(initial (fail SATFullDecision.machine run)).1,by simp [m]⟩

theorem clock (r n : Nat) : cost r n ≤ 2^((2*r+366)*(n+2)^2) := by
  let e := 364*(n+2)^2
  have one : 1 ≤ (n+2)^2 := Nat.pow_pos (by omega)
  have pad := Nat.mul_le_mul_left (2*r+2) one
  rw [Nat.mul_one] at pad
  have le : 2*r+1+e+1 ≤ (2*r+366)*(n+2)^2 := by
    rw [show 2*r+366 = 2*r+2+364 by omega,Nat.add_mul]
    unfold e
    omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right (2*r+1) e)
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left e (2*r+1))
  have h₃ : 2*r+1 < 2^(2*r+1) := Nat.lt_two_pow_self
  change 2*r+1+2^e ≤ _
  rw [Nat.pow_succ]
  omega

theorem membership (r : Nat) : InEXPTIME (language r) :=
  InEXPTIME.of_bound ⟨_,_,machine r,decision r⟩ (2*r+366) 2 (clock r)

end ATL.Complexity.FixedDecision
