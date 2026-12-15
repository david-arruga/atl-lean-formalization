import ATL.Complexity.StrategicCases

/-! A total, one-tape decider for the propositional sublanguage of
the original encoding, including arbitrary legal game data. -/
namespace ATL.Complexity.BooleanDecision
open Encoding Instructions IndexedDecision StrategicCases DecisionSeq

variable {k p : Nat}

def propositional : InputFormula k p → Bool
  | .atom _ => true
  | .neg f => propositional f
  | .disj f g => propositional f && propositional g
  | _ => false

def allowed : Op k p → Bool
  | .atom _ | .neg | .disj => true
  | _ => false

def policy : Policy := fun _ => allowed

theorem syntax_iff (f : InputFormula k p) :
    (code f).reverse.all allowed = propositional f := by
  induction f <;> simp_all [code,propositional,allowed,Bool.and_comm]

def language (w : Word) : Prop :=
  ∃ x, w = encodeGame x ∧ propositional x.formula = true ∧
    x.game.toModel.Satisfies x.formula.decode x.start

theorem correct (w : Word) : answer policy w = true ↔ language w := by
  rw [semantic]
  simp only [language,supported,policy,syntax_iff]

def reject : IndexedSwitch.Body := ⟨_,stop 45 false⟩
def bodies : Bodies := ⟨reject,reject,reject⟩
abbrev machine := IndexedDecision.machine (control bodies)

theorem cases_ok (x : GameInput) : Cases bodies policy x 0 := by
  refine ⟨fun _ => rfl,rfl,rfl,?_,?_,?_⟩ <;>
    intro a i _ _ _ st _ _ _ <;> exact ⟨0,Nat.le_refl _,stopped _ _ false⟩

theorem steps_ok (x : GameInput) :
    IndexedLoop.Local (control bodies) x (policy x) (62*((encodeGame x).length+2)^3) := by
  simpa only [Nat.zero_add] using steps (cases_ok x)

def time (N : Nat) := cost N (62*(N+2)^3)

theorem decides (w : Word) :
    ∃ t ≤ time w.length, ∃ b, machine.FirstHalt w t b ∧ (b = true ↔ language w) := by
  obtain ⟨t,l,p⟩ := total (B := fun N => 62*(N+2)^3) (P := policy) steps_ok w
  exact ⟨t,l,_,p,correct w⟩

theorem sextic (N : Nat) : time N ≤ 300*(N+5)^6 := by
  have rise (i : Nat) (h : i ≤ 6) : (N+2)^i ≤ (N+5)^6 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) i) (Nat.pow_le_pow_right (by omega) h)
  have a : N*(62*(N+2)^3) ≤ 62*(N+5)^6 := by
    rw [Nat.mul_left_comm,Nat.mul_comm N]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (rise 4 (by decide))
    rw [show 4 = 3+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := rise 1 (by decide)
  rw [Nat.pow_one] at h
  have b : 2*((N+2)^2) ≤ (N+5)^6 := by
    apply Nat.le_trans _ (rise 3 (by decide))
    rw [show 3 = 2+1 by decide,Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold time cost WordValidator.time budget
  omega

theorem bounded : DTime (fun N => 300*(N+5)^6) language := by
  refine ⟨_,_,machine,fun w => ?_⟩
  obtain ⟨t,l,h⟩ := decides w
  exact ⟨t,Nat.le_trans l (sextic _),h⟩

theorem membership : InP language := by
  apply InP.of_bound bounded (300*3^6) 6
  intro N
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end ATL.Complexity.BooleanDecision
