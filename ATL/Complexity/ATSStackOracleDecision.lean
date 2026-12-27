import ATL.Complexity.ATSStackOracleTrace
import ATL.Complexity.ATSOracleDialogue

/-! Transfer a polynomial bound on oracle stack steps to a single
physical oracle machine, uniformly on all inputs. The oracle itself
is arbitrary and the table does not depend on it. -/
namespace ATL.Complexity.ATSStack.Oracle
open Encoding

theorem slot_poly (n d : Nat) : slot n ((n+2)^d) ≤ 6*(n+2)^(d+(d+1)) := by
  have a := Program.elapsed_poly n d
  have b : (n+2)^d ≤ (n+2)^(d+(d+1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [slot]; omega

variable {Q K A : Type} [Listing Q] [Listing K] [Listing A]
  (P : Table Q K A) (O : Word → Bool) (w : Word)

theorem physical_decision {L : Language} {T : Nat → Nat} (h : DecidesWithin P O L T)
    (j : Nat) (bound : ∀ n, slot n (T n) ≤ (n+2)^j) :
    ATSOracleTape.DecidesWithin (compile P) O L j := by
  intro w
  obtain ⟨i,hi,b,endAt,ok⟩ := h w
  have ans := (snapshot P O w i).result.trans endAt
  have le : slot w.length i ≤ ATSOracleTape.clock j w.length :=
    Nat.le_trans (slot_mono _ hi) (bound _)
  have f := stable O w _ ans le
  refine ⟨b,?_,ok⟩
  rw [ATSOracleTape.observe,f]; exact ans

theorem polynomial {L : Language} (d : Nat)
    (h : DecidesWithin P O L (fun n => (n+2)^d)) :
    ATSOracleTape.DecidesWithin (compile P) O L (6+(d+(d+1))) :=
  physical_decision P O h _ fun n =>
    Nat.le_trans (slot_poly n d) (absorb_coefficient _ _ _)

/-- Every physical time belongs to a single slot interval. -/
theorem locate (n t : Nat) : ∃ i, slot n i ≤ t ∧ t < slot n (i+1) := by
  induction t with
  | zero =>
    refine ⟨0,?_,?_⟩
    · simp [slot,Program.elapsed]
    · rw [slot_next]; omega
  | succ t ih =>
    obtain ⟨i,a,b⟩ := ih
    by_cases h : t+1 < slot n (i+1)
    · exact ⟨i,by omega,h⟩
    · refine ⟨i+1,by omega,?_⟩
      rw [slot_next n (i+1)]; omega

theorem exact_query (t : Nat) (v : Word) :
    request P (ATSOracleTape.run (compile P) O w t) = some v ↔
      ∃ i, t = slot w.length i ∧ submitted P (run P O w i) = some v := by
  constructor
  · intro h
    obtain ⟨i,lo,hi⟩ := locate w.length t
    by_cases a : t = slot w.length i
    · subst t
      exact ⟨i,rfl,(snapshot P O w i).query.symm.trans h⟩
    · rw [(snapshot P O w i).silent t (by omega) hi] at h; contradiction
  · rintro ⟨i,rfl,h⟩
    rw [(snapshot P O w i).query]; exact h

end ATL.Complexity.ATSStack.Oracle
