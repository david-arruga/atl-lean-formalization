import ATL.Complexity.IndexedBudget

/-! Only the strategic bodies remain parameters. The table is fixed
before the input and dispatch itself is charged. -/
namespace ATL.Complexity.StrategicCases
open Encoding Instructions IndexedSwitch IndexedAtom IndexedDecision

structure Bodies where
  next : Body
  always : Body
  reach : Body

def table (d : Bodies) : Table :=
  ⟨⟨_,IndexedAtom.machine⟩,⟨_,RowTrack.lift MarkedNeg.machine⟩,
    ⟨_,RowTrack.lift StackDisj.handler⟩,d.next,d.always,d.reach⟩

abbrev control (d : Bodies) := IndexedSwitch.machine (table d)

structure Cases (d : Bodies) (P : Policy) (x : GameInput) (b : Nat) : Prop where
  atom : ∀ a, P x (.atom a) = true
  neg : P x .neg = true
  disj : P x .disj = true
  next : ∀ c, Step x d.next.tm (.next c) (P x (.next c)) b
  always : ∀ c, Step x d.always.tm (.always c) (P x (.always c)) b
  reach : ∀ c, Step x d.reach.tm (.until c) (P x (.until c)) b

theorem limit (N : Nat) : StackDisj.cost N + 6 ≤ 10*(N+2)^3 := by
  have a := BooleanCore.bound N 0 0
  have h : (N+2)^2 ≤ (N+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact Nat.le_trans (by simpa using a : StackDisj.cost N + 6 ≤ 10*(N+2)^2)
    (Nat.mul_le_mul_left _ h)

variable {d : Bodies} {x : GameInput} {P : Policy} {b : Nat}

theorem steps (h : Cases d P x b) :
    IndexedLoop.Local (control d) x (P x) (b+62*((encodeGame x).length+2)^3) := by
  intro o i m r e st out room g
  let N := (encodeGame x).length
  have z : Step x (select (table d) o).tm o (P x o)
      (b+52*(N+2)^3+StackDisj.cost N) := by
    cases o with
    | atom a =>
      rw [h.atom]
      exact mono x (atom x a) (by have := cubic N; unfold N at *; omega)
    | neg =>
      rw [h.neg]
      exact mono x (lift x (MarkedNeg.handles x))
        (by unfold N MarkedNeg.cost StackDisj.cost; omega)
    | disj =>
      rw [h.disj]
      exact mono x (lift x (StackDisj.handles x)) (Nat.le_add_left ..)
    | next c =>
      intro j u w f s t l a
      obtain ⟨v,k,p⟩ := h.next c j u w f s t l a
      exact ⟨v,by omega,p⟩
    | always c =>
      intro j u w f s t l a
      obtain ⟨v,k,p⟩ := h.always c j u w f s t l a
      exact ⟨v,by omega,p⟩
    | «until» c =>
      intro j u w f s t l a
      obtain ⟨v,k,p⟩ := h.reach c j u w f s t l a
      exact ⟨v,by omega,p⟩
  obtain ⟨t,l,p⟩ := handler _ x o _ _ z i m r e st out room g
  exact ⟨t,by have := limit N; unfold N at *; omega,p⟩

def all : Policy := fun _ _ => true

theorem unrestricted (w : Word) : answer all w = modelCheck w := by
  unfold answer modelCheck
  cases decodeGame w <;> simp [supported,all]

theorem sufficient (c e : Nat)
    (ops : ∀ x, let b := c*((encodeGame x).length+2)^e
      (∀ a, Handles x d.next.tm (.next a) b) ∧
      (∀ a, Handles x d.always.tm (.always a) b) ∧
      (∀ a, Handles x d.reach.tm (.until a) b)) :
    InP CanonicalDecision.target := by
  have h : ∀ x, IndexedLoop.Local (control d) x (all x)
      ((c+62)*((encodeGame x).length+2)^(max e 3)) := by
    intro x o i m r f st out room g
    obtain ⟨a,y,u⟩ := ops x
    have z : Cases d all x (c*((encodeGame x).length+2)^e) :=
      ⟨fun _ => rfl,rfl,rfl,a,y,u⟩
    obtain ⟨t,l,p⟩ := steps z o i m r f st out room g
    refine ⟨t,Nat.le_trans l ?_,p⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..)))
  change InP (fun w => modelCheck w = true)
  simpa only [unrestricted] using
    IndexedBudget.membership (P := all) (c+62) (max e 3) h

end ATL.Complexity.StrategicCases
