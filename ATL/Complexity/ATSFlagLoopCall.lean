import ATL.Complexity.ATSFlagLoopCopy

/-! Lift a bounded successful computation, even when it halts early.
Every surviving work symbol is removed before the next iteration. -/
namespace ATL.Complexity.ATSRetained.Loop
open Encoding ATSStack
variable {Q K : Type} [Listing K] (P : Program Q K Bool) (index : K → Bool)
  (out : Option K) (n : Nat) (s : Stacks K Bool) (r : Word)
local notation "walk" => Program.Path (machine P index out)

def inside (n : Nat) (s : Stacks K Bool) (r : Word) (x : State Q K Bool) :=
  atPhase (.call x.control) n r s nils x.stacks

theorem call (t : Nat) (x : State Q K Bool) :
    walk (inside n s r x) t (inside n s r (P.runFrom x t)) := by
  induction t generalizing x with
  | zero => exact .refl _
  | succ t ih =>
    rw [Program.runFrom_step]
    cases e : P.answer x.control with
    | some b =>
      have eq : P.tick x = x := by rw [Program.tick,e]
      rw [eq]
      exact (ih x).mono (by omega)
    | none =>
      have a : walk (inside n s r x) 1 (inside n s r (P.tick x)) := by
        apply Program.Path.step
        simp only [inside,atPhase,Program.tick,machine,e,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,tops]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      exact (a.trans (ih _)).mono (by omega)

theorem leave (x : State Q K Bool) (yes : P.answer x.control = some true) :
    walk (inside n s r x) 1 (atPhase .drain n r s nils x.stacks) := by
  apply Program.Path.step
  simp only [inside,atPhase,Program.tick,machine,yes]
  rfl

def read (out : Option K) (w : Stacks K Bool) : Word := (out.map w).getD []

omit [Listing K] in
theorem collect (w : Stacks K Bool) :
    (read out (rest w)).reverse ++ (push (out.bind (tops w))).act r =
      (read out w).reverse ++ r := by
  cases out with
  | none => rfl
  | some i =>
    simp only [read,rest,Option.map_some,Option.getD_some,Option.bind_some,tops]
    cases w i <;> simp [push,Op.act]

theorem drain (l : Nat) (w : Stacks K Bool) (h : Fits w l) :
    walk (atPhase .drain n r s nils w) (l+1)
      (atPhase .test n ((read out w).reverse ++ r) s nils nils) := by
  have stop (u : Word) : walk (atPhase .drain n u s nils nils) 1
      (atPhase .test n ((read out nils).reverse ++ u) s nils nils) := by
    have e : read out nils = [] := by cases out <;> rfl
    rw [e]
    apply Program.Path.step
    simp only [Program.tick,machine,atPhase,tops,nils,any,List.head?_nil,Option.isSome_none]
    simp
    rfl
  induction l generalizing w r with
  | zero =>
    rw [inactive (doneAtZero h)]
    exact stop r
  | succ l ih =>
    cases e : any (tops w) with
    | false =>
      rw [inactive e]
      exact (stop r).mono (by omega)
    | true =>
      have step : walk (atPhase .drain n r s nils w) 1
          (atPhase .drain n ((push (out.bind (tops w))).act r) s nils (rest w)) := by
        apply Program.Path.step
        unfold tops at e
        simp only [Program.tick,machine,atPhase,tops,e,↓reduceIte]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      have a := ih ((push (out.bind (tops w))).act r) (rest w) (shorter h)
      rw [collect] at a
      exact (step.trans a).mono (by omega)

end ATL.Complexity.ATSRetained.Loop
