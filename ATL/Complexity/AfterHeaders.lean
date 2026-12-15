import ATL.Complexity.GameHeaders

/-! A sufficient continuation contract for MC-006. The quantifiers
include malformed suffixes and one machine must cover every signature. -/
namespace ATL.Complexity.AfterHeaders
open Encoding Block DecisionLink DecisionSeq GameHeaders

variable {n a : Nat} {T : Nat → Nat} {N : Machine n a}

def Solves (N : Machine n a) (T : Nat → Nat) : Prop :=
  ∀ (k p q : Positive) (r : Word),
    let w := bits k p q r
    ∃ t ≤ T w.length, ∃ j s, Call N (consumed k p q) (Machine.initialTape w)
      t (modelCheck w) j s

theorem decide_within (h : Solves N T) :
    (follow (machine a) N).DecidesWithin (fun w => modelCheck w = true)
      (fun m => m+1+T m) := by
  intro w
  cases e : HeaderSequence.read 3 w with
  | none =>
    obtain ⟨t,le,halt,_,_,reject⟩ := early N e
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,halt,by simp [reject]⟩
  | some r =>
    obtain ⟨k,p,q,rfl⟩ := exact_read.mp e
    obtain ⟨t,le,j,s,run⟩ := h k p q r
    have len := length k p q r
    exact ⟨consumed k p q+t,Nat.add_le_add (by omega) le,_,(linked N run).1,Iff.rfl⟩

theorem polynomial (h : Solves N T) (c d : Nat) (bound : ∀ m, T m ≤ c*(m+2)^d) :
    InP (fun w => modelCheck w = true) := by
  apply InP.of_bound ⟨_,_,_,decide_within h⟩ (c+1) (d+1)
  intro m
  have large := Nat.pow_le_pow_right (n := m+2) (by omega) (Nat.le_succ d)
  have old := Nat.le_trans (bound m) (Nat.mul_le_mul_left c large)
  have new : m+2 ≤ (m+2)^(d+1) := by
    simpa using Nat.pow_le_pow_right (n := m+2) (by omega) (show 1 ≤ d+1 by omega)
  rw [Nat.succ_mul]
  rw [Nat.add_comm (m+1)]
  exact Nat.add_le_add old (Nat.le_trans (Nat.le_succ _) new)

end ATL.Complexity.AfterHeaders
