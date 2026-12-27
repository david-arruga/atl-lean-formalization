import ATL.Complexity.ImplicitEvalTable

/-! Physical evaluation of the prepared word costs one transition per bit plus the stop. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded ATSStack

open ATSRetained.Family
variable {k : Nat}

theorem run (v : Fin k → Nat) (f : Guard k) (w r : Word) :
    table.Path (atState .read ((code v f).reverse ++ w) r) (code v f).length
      (atState .read w (f.eval v :: r)) := by
  induction f generalizing w r with
  | top => exact literal w r true
  | atom i t => exact literal w r (v i == t)
  | neg f ih =>
    simp only [code,List.reverse_append,List.append_assoc,List.length_append,Guard.eval]
    exact ((ih _ _).trans (neg w r _)).mono (by simp; omega)
  | conj f g ih jh =>
    simp only [code,List.reverse_append,List.append_assoc,List.length_append,Guard.eval]
    exact (((jh _ _).trans (ih _ _)).trans (binary w r _ _ false)).mono (by simp; omega)
  | disj f g ih jh =>
    simp only [code,List.reverse_append,List.append_assoc,List.length_append,Guard.eval]
    exact (((jh _ _).trans (ih _ _)).trans (binary w r _ _ true)).mono (by simp; omega)

theorem compute {X : Type} {C : Context X} {k : X → Nat}
    {v : (x : X) → Fin (k x) → Nat} {f : (x : X) → Guard (k x)}
    (h : Emit C (fun x => code (v x) (f x))) :
    Bit C (fun x => (f x).eval (v x)) := by
  apply (reverse h).pass table (fun | false => some () | true => none) true 1 1
  intro x l fit
  have b : (code (v x) (f x)).reverse.length ≤ l := fit ()
  rw [List.length_reverse] at b
  have t := run (v x) (f x) [] []
  rw [List.append_nil] at t
  have a : table.Path (atState .read [] [(f x).eval (v x)]) 1
      (atState .done [] [(f x).eval (v x)]) := .step rfl
  have e : table.enter (fun | false => some () | true => none)
      (fun _ => (code (v x) (f x)).reverse) =
      atState .read (code (v x) (f x)).reverse [] := by
    unfold ATSStack.Program.enter atState
    congr 1
    funext j
    cases j <;> rfl
  rw [e]
  exact ⟨_,(t.trans a).mono (by simp; omega),rfl,rfl⟩

end ATL.Complexity.Implicit.Evaluate
