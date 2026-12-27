import ATL.Complexity.ATSReplaySATRows

/-! Total physical stack-step bound for verifying an arbitrary query
from a supplied certificate. The initial stacks are distributed by
the enclosing replay, before entry to the subroutine. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack ATSClauses.Binary

def entry (q z : Word) : S :=
  ⟨program.start,fun k => match init k with
    | none => []
    | some false => q
    | some true => z⟩

theorem entry_load (q z : Word) : entry q z = load q z .header q [] := by
  apply congrArg (State.mk Q.header)
  funext k
  cases k <;> rfl

theorem executes (q z : Word) :
    Ends (entry q z) (64*(q.length+1)^2) (check q z).out := by
  rw [entry_load]
  have p := load_all q z q.length q [] (Nat.le_refl _)
  have lin : q.length+1 ≤ (q.length+1)^2 := Nat.le_self_pow (by decide) _
  dsimp only [check]
  cases e : (parse q).out with
  | none =>
    change (readForm q.length q).out = none at e
    rw [e] at p
    obtain ⟨y,h,t⟩ := p
    exact ⟨y,h.mono (by omega),t⟩
  | some f =>
    have word := (parse_iff _ _).mp e
    obtain ⟨a,b⟩ := dimensions e
    change (readForm q.length q).out = some f at e
    rw [e] at p
    dsimp only at p
    rw [List.append_nil] at p
    have r := restore_book .c true q (dict (names f)).reverse [] z
    rw [List.reverse_reverse,List.append_nil] at r
    have u := rows (names f) z f (name_mem f)
    rw [← word] at u
    apply before (p.trans r) u
    have c := dict_bound (names f)
    have l : f.length * (36*cells (names f)+40) ≤ 40*(q.length+1)^2 := by
      rw [Nat.pow_two,Nat.mul_left_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [List.length_reverse]
    omega

theorem runs (q z : Word) :
    ∃ t ≤ 1024*(q.length+1)^2, program.answer (program.runFrom
      ⟨program.start,fun k => match init k with
        | none => []
        | some false => q
        | some true => z⟩ t).control = some (check q z).out := by
  obtain ⟨y,⟨t,h,e⟩,a⟩ := executes q z
  refine ⟨t,by omega,?_⟩
  change program.answer (program.runFrom (entry q z) t).control = _
  rw [e,a]
  rfl

theorem answer (q z : Word) :
    ∃ t ≤ 64*(q.length+1)^2, program.answer (program.runFrom (entry q z) t).control =
      some (ATSSAT.check q (z.take q.length)).out := by
  obtain ⟨y,⟨t,h,e⟩,a⟩ := executes q z
  refine ⟨t,h,?_⟩
  rw [e,a,agreement]
  rfl

end ATL.Complexity.ATSReplaySAT
