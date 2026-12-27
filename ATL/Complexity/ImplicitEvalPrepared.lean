import ATL.Complexity.ImplicitEvalTrace

/-! The scanner writes exactly the evaluated prefix code, independently of any following fields. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded ATSStack

open Reader
open ATSPromise.Syntax (K pos)
variable {k : Nat}

theorem stretch (v : Fin k → Nat) (f : Guard k) (s n : Nat) (r : Word)
    (t : Nat → Nat) (l : ∀ i, 2*(Wire.put f r).length+1 ≤ t i) :
    ∃ b : Nat → Nat, (∀ i, 2*r.length+1 ≤ b i) ∧
      trace v (s+1) (Wire.put f r) t (n+f.size) = code v f ++ trace v s r b n := by
  induction f generalizing s n r t with
  | top =>
    obtain ⟨b,h,e⟩ := shiftTrace (Token.top r) v s n t l
    exact ⟨b,h,e⟩
  | atom i z =>
    obtain ⟨b,h,e⟩ := shiftTrace (Token.atom i z r) v s n t l
    change _ = [leaf k (assignment v) (putIndex i (putHeader z r)),true] ++ _ at e
    rw [resolveLeaf] at e
    exact ⟨b,h,e⟩
  | neg f ih =>
    obtain ⟨b,h,e⟩ := shiftTrace (Token.neg (Wire.put f r)) v s (n+f.size) t l
    obtain ⟨c,u,d⟩ := ih s n r b h
    refine ⟨c,u,?_⟩
    rw [Guard.size,← Nat.add_assoc,Wire.put,e,d,code,List.append_assoc]
    rfl
  | conj f g ih jh =>
    obtain ⟨b,h,e⟩ := shiftTrace (Token.conj (Wire.put f (Wire.put g r))) v s
      (n+g.size+f.size) t l
    obtain ⟨c,u,d⟩ := ih (s+1) (n+g.size) (Wire.put g r) b h
    obtain ⟨a,z,y⟩ := jh s n r c u
    refine ⟨a,z,?_⟩
    rw [Guard.size,show n + (f.size + g.size + 1) = n+g.size+f.size+1 by omega,
      Wire.put,e,d,y,code,List.append_assoc,List.append_assoc]
    rfl
  | disj f g ih jh =>
    obtain ⟨b,h,e⟩ := shiftTrace (Token.disj (Wire.put f (Wire.put g r))) v s
      (n+g.size+f.size) t l
    obtain ⟨c,u,d⟩ := ih (s+1) (n+g.size) (Wire.put g r) b h
    obtain ⟨a,z,y⟩ := jh s n r c u
    refine ⟨a,z,?_⟩
    rw [Guard.size,show n + (f.size + g.size + 1) = n+g.size+f.size+1 by omega,
      Wire.put,e,d,y,code,List.append_assoc,List.append_assoc]
    rfl

theorem prepared (v : Fin k → Nat) (f : Guard k) (r : Word) :
    let w := Wire.put f r
    trace v 1 w (fun _ => 2*w.length+1) w.length = code v f := by
  let n := (Wire.put f r).length - f.size
  obtain ⟨b,h,e⟩ := stretch v f 0 n r (fun _ => 2*(Wire.put f r).length+1) (fun _ => Nat.le_refl _)
  have z (i : Nat) : block v 0 r (b i) i = [] := by
    have d : scanner.Path (entry k i 0 r) 1 (pos .done r i 0 0 (indexWidth k) 0) := by
      cases i <;> exact .step rfl
    unfold block
    rw [scanner.stable d (b:=true) rfl (by have := h i; omega)]
    rfl
  have a : trace v 0 r b n = [] := by simp [trace,z]
  rw [a,List.append_nil,show n+f.size = (Wire.put f r).length by unfold n; rw [Wire.length]; omega] at e
  exact e

end ATL.Complexity.Implicit.Evaluate
