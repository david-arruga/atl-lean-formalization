import ATL.Encoding.RelationStackBank

/-! Composition without restarting the one-tape machine. The left
controller can reject or transfer a routed bank to the right controller.
The transfer takes one charged sweep, even with no payload. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward Stack

variable {Q R I : Type}

structure Stage (Q R I : Type) where
  start : Q
  input : Bool → Column I
  answer : Q → Option Bool
  rule : Q → Column I → (Q ⊕ R) × Plan I

variable (A : Stage Q R I) (B : Controller R I)

def chain : Controller (Q ⊕ R) I where
  start := .inl A.start
  input := A.input
  answer
    | .inl p => A.answer p
    | .inr p => B.answer p
  rule
    | .inl p,c => A.rule p c
    | .inr p,c =>
      let v := B.rule p c
      (.inr v.1,v.2)

theorem continue_right {p s d b} (r : First B p s d b) :
    First (chain A B) (.inr p) s d b := by
  induction r with
  | stop halt => exact .stop halt
  | more live _ ih => exact .more live ih

inductive Transfer : Q → Data I → Nat → R → Data I → Prop
  | exit {p s q a} (live : A.answer p = none)
      (step : A.rule p (column s 0) = (.inr q,a)) :
      Transfer p s 1 q (apply a s)
  | more {p s d q a u v} (live : A.answer p = none)
      (step : A.rule p (column s 0) = (.inl q,a))
      (rest : Transfer q (apply a s) d u v) : Transfer p s (d+1) u v

theorem transfer {p s d q u e b} (r : Transfer A p s d q u) (f : First B q u e b) :
    First (chain A B) (.inl p) s (d+e) b := by
  induction r with
  | exit live step =>
    rw [Nat.one_add]
    refine .more live ?_
    simp only [chain,step]
    exact continue_right A B f
  | more live step _ ih =>
    rw [Nat.succ_add]
    refine .more live ?_
    simp only [chain,step]
    exact ih f

variable (P : Local.Program Q) (start : Q) (input : Bool → Column Port)
  (handoff : Q → Bank (Option Bool) → R × Plan Port)

def before : Stage Q R Port where
  start := start
  input := input
  answer _ := none
  rule q v :=
    if P.final q then
      let z := handoff q (unpack v)
      (.inr z.1,z.2)
    else
      let z := P.rule q (unpack v)
      (.inl z.1,actions z.2)

theorem before_run (x : Local.State Q) (d : Nat)
    (last : P.final (Local.run P d x).pc = true)
    (live : ∀ j, j < d → P.final (Local.run P j x).pc = false) :
    let y := Local.run P d x
    let z := handoff y.pc (Stack.top y.data)
    Transfer (before P start input handoff) x.pc (pack x.data) (d+1)
      z.1 (apply z.2 (pack y.data)) := by
  induction d generalizing x with
  | zero =>
    change P.final x.pc = true at last
    apply Transfer.exit rfl
    simp [before,tops,last,Local.run]
  | succ d ih =>
    have active : P.final x.pc = false := live 0 (by omega)
    have rest := ih (Local.step P x) last (fun j h => live (j+1) (by omega))
    let z := P.rule x.pc (Stack.top x.data)
    refine Transfer.more (q := z.1) (a := actions z.2) rfl ?_ ?_
    · simp [before,tops,active,z]
    · rw [actions_eq]
      simpa only [z,Local.run,Local.step,active,Bool.false_eq_true,if_false] using rest

end ATL.Encoding.Listed.Relation.StackSweep
