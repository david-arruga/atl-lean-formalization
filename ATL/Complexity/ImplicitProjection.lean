import ATL.Complexity.ImplicitLength
import ATL.Complexity.ATSAdaptiveEquivalence

/-! Two fixed-length Boolean blocks. The deterministic machine
recognizes counterexamples, so all of its computation variables
can be put in the second block of the reduced formula. -/
namespace ATL.Complexity.Implicit.Projection
open Encoding ATSVerifier ATSClauses Listed.Relation.VM

def accepts (V : Language) (w : Word) (p k : Nat) :=
  ∃ x : Fin p → Bool, ∀ z : Word, z.length = k → ¬V (prefixOf w ++ (List.ofFn x ++ z))

def Class (L : Language) :=
  ∃ V s j, InP V ∧ ∀ w : Word, L w ↔ accepts V w ((w.length+2)^s) ((w.length+2)^j)

variable {m : Nat}

def missed (c : List (Fin m × Bool)) : Boolean.Formula m :=
  Expr.fold true (fun l => .read (l.1,!l.2)) c

def reject (f : CNF.Form m) : Boolean.Formula m := Expr.fold false missed f

theorem missed_iff (c : List (Fin m × Bool)) (x : Fin m → Bool) :
    Boolean.satisfy (missed c) x = true ↔ ∀ l ∈ c, x l.1 ≠ l.2 := by
  simp only [Boolean.satisfy,missed,Expr.all,Expr.eval,beq_iff_eq]
  simp

theorem reject_iff (f : CNF.Form m) (x : Fin m → Bool) :
    Boolean.satisfy (reject f) x = true ↔ ¬CNF.Holds f x := by
  have g : Boolean.satisfy (reject f) x = true ↔ ∃ c ∈ f, Boolean.satisfy (missed c) x = true :=
    Expr.any ..
  simp only [g,missed_iff,CNF.Holds]
  simp only [Classical.not_forall,not_exists,not_and,ne_eq,exists_prop]

def first (p m : Nat) (i : Fin m) := decide (i.val < p)

def fixed (p : Nat) (x : Fin p → Bool) (v : Fin m → Bool) :=
  ∀ i : Fin m, ∀ h : i.val < p, v i = x ⟨i.val,h⟩

theorem game (f : CNF.Form m) (p : Nat) (l : p ≤ m) :
    Boolean.truth (first p m) (reject f) ↔
      ∃ x : Fin p → Bool, ∀ v, fixed p x v → ¬CNF.Holds f v := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i => x ⟨i.val,by omega⟩,fun v a => ?_⟩
    have e : (fun i => if first p m i then x i else v i) = v := by
      funext i
      by_cases t : i.val < p
      · simp only [first,t,decide_true,if_true]
        exact (a i t).symm
      · simp [first,t]
    exact (reject_iff ..).mp (e ▸ h v)
  · rintro ⟨x,h⟩
    refine ⟨fun i => if a : i.val < p then x ⟨i.val,a⟩ else false,
      fun v => (reject_iff ..).mpr (h _ ?_)⟩
    intro i a
    simp [first,a]

end ATL.Complexity.Implicit.Projection
