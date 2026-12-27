import ATL.Complexity.ATSFlagLoop

/-! All sources may have different lengths. Empty columns stop moving
individually and the final all-empty test costs a command. -/
namespace ATL.Complexity.ATSRetained.Loop
open Encoding ATSStack
variable {Q K : Type} [Listing K] (P : Program Q K Bool) (index : K → Bool)
  (out : Option K) (n : Nat) (r : Word)
local notation "walk" => Program.Path (machine P index out)

theorem save (l : Nat) (s t : Stacks K Bool) (h : Fits s l) :
    walk (atPhase .save n r s t nils) (l+1)
      (atPhase .load n r nils (merge s t) nils) := by
  have stop (t : Stacks K Bool) : walk (atPhase .save n r nils t nils) 1
      (atPhase .load n r nils t nils) := by
    apply Program.Path.step
    simp only [Program.tick,machine,atPhase,tops,nils,any,List.head?_nil,Option.isSome_none]
    simp
    rfl
  induction l generalizing s t with
  | zero =>
    rw [inactive (doneAtZero h),empty_merge]
    exact stop t
  | succ l ih =>
    cases e : any (tops s) with
    | false =>
      rw [inactive e,empty_merge]
      exact (stop t).mono (by omega)
    | true =>
      have step : walk (atPhase .save n r s t nils) 1
          (atPhase .save n r (rest s) (move s t) nils) := by
        apply Program.Path.step
        unfold tops at e
        simp only [Program.tick,machine,atPhase,tops]
        simp only [e,↓reduceIte]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      have a := ih (rest s) (move s t) (shorter h)
      rw [cancel] at a
      exact (step.trans a).mono (by omega)

theorem load (l : Nat) (s t : Stacks K Bool) (h : Fits s l) :
    walk (atPhase .load n r t s t) (l+1)
      (atPhase (.call P.start) n r (merge s t) nils (merge s t)) := by
  have stop (t : Stacks K Bool) : walk (atPhase .load n r t nils t) 1
      (atPhase (.call P.start) n r t nils t) := by
    apply Program.Path.step
    simp only [Program.tick,machine,atPhase,tops,nils,any,List.head?_nil,Option.isSome_none]
    simp
    rfl
  induction l generalizing s t with
  | zero =>
    rw [inactive (doneAtZero h),empty_merge]
    exact stop t
  | succ l ih =>
    cases e : any (tops s) with
    | false =>
      rw [inactive e,empty_merge]
      exact (stop t).mono (by omega)
    | true =>
      have step : walk (atPhase .load n r t s t) 1
          (atPhase .load n r (move s t) (rest s) (move s t)) := by
        apply Program.Path.step
        unfold tops at e
        simp only [Program.tick,machine,atPhase,tops]
        simp only [e,↓reduceIte]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      have a := ih (rest s) (move s t) (shorter h)
      rw [cancel] at a
      exact (step.trans a).mono (by omega)

theorem prepare (l : Nat) (s : Stacks K Bool) (h : Fits s l) :
    walk (atPhase .save n r s nils nils) (2*l+2)
      (atPhase (.call P.start) n r s nils s) := by
  have a := save P index out n r l s nils h
  have b := load P index out n r l (rev s) nils (by
    intro i
    simpa only [rev,List.length_reverse] using h i)
  have e : rev (rev s) = s := by funext i; exact List.reverse_reverse _
  rw [reverse_merge] at a b
  rw [e] at b
  exact (a.trans b).mono (by omega)

end ATL.Complexity.ATSRetained.Loop
