import ATL.Complexity.ATSPromiseSyntax

/-! The two masks of a promised query. Tags can be consumed
without validation only because the exact source form is known. -/
namespace ATL.Complexity.ATSPromise.View
open Encoding Listed ATSRetained.Family
variable {X : Type} {C : Context X} {s : X → Source}
  {m : (x : X) → Vector Bool (s x).players.val} {a : (x : X) → Fin (s x).atoms.val}

theorem bitAt {n : X → Nat} {u : (x : X) → Vector Bool (n x)} {w : X → Word}
    {i : (x : X) → Fin (n x)} (d : Emit C (fun x => (u x).toList ++ w x))
    (h : Num C (fun x => (i x).val)) : Bit C (fun x => (u x)[(i x).val]) := by
  have t := lookup d h (fun b => b.getD false)
  have e (x : X) : ((u x).toList ++ w x)[(i x).val]? = some ((u x)[(i x).val]) := by
    rw [List.getElem?_append_left (by simp),List.getElem?_eq_getElem (by simp)]
    simp
  simpa only [e,Option.getD_some] using t

theorem mask (v : View C s) (f : ∀ x, (s x).formula = .next (m x) (.atom (a x))) :
    Emit C (fun x => (m x).toList ++ putTree (InputFormula.atom (k:=(s x).players.val) (a x)) []) := by
  have t := v.formula
  simp only [f,putTree] at t
  exact strip (u:=fun _ => [false,true,true]) t (constant C 3) (fun _ => rfl)

theorem atom (v : View C s) (f : ∀ x, (s x).formula = .next (m x) (.atom (a x))) :
    Num C (fun x => (a x).val) := by
  have t := strip (v.mask f) v.players (fun _ => Vector.length_toList)
  have d : Emit C (fun x => putIndex (a x) [] ++ []) := by
    simp only [List.append_nil]
    exact strip (u:=fun _ => [false,false,false]) t (constant C 3) (fun _ => rfl)
  exact (Address.read v.atoms d).1

theorem label (v : View C s) (h : Num C (fun x => (a x).val))
    {i : (x : X) → Fin (s x).states.val} (b : Num C (fun x => (i x).val)) :
    Bit C (fun x => ((s x).rows (i x)).labels[(a x).val]) :=
  bitAt (v.atRow b) h

end ATL.Complexity.ATSPromise.View
