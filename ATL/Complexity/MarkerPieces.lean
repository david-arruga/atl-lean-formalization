import ATL.Complexity.FlatTriple
import ATL.Complexity.MarkerCorrect

/-! A physical prefix scan as an ordered concatenation. After the last slot all remaining probes contribute the empty word. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}

def piece (k p n s : Nat) (w : Word) (t : Nat) (P : Word → Word) :=
  let v := scanner.runFrom (entry k p n s w) t
  if (v.stacks .slots).isEmpty then [] else P (v.stacks .src)

def sweep (k p s : Nat) (w : Word) (N : Nat) (t : Nat → Nat) (P : Word → Word) :=
  (List.finRange N).flatMap (fun i => piece k p i.val s w (t i.val) P)

theorem shift {w r : Word} {d N : Nat} {t : Nat → Nat}
    (h : Token k p w d r) (s : Nat) (a : FlatSAT.clocked w N t) (P : Word → Word) :
    ∃ b, FlatSAT.clocked r (N-1) b ∧
      sweep k p (s+1) w N t P = P w ++ sweep k p (s+d) r (N-1) b P := by
  have short := h.short
  obtain ⟨len,gt⟩ := a
  have y : scanner.Path (entry k p 0 (s+1) w) 1 (pos .done w 0 (s+1) k (indexWidth p) 0) := .step rfl
  have u : piece k p 0 (s+1) w (t 0) P = P w := by
    unfold piece
    rw [scanner.stable y (b:=true) rfl (by have := gt 0; omega)]
    rfl
  have g (i : Nat) : ∃ c, 2*r.length+1 ≤ c ∧
      piece k p (i+1) (s+1) w (t (i+1)) P = piece k p i (s+d) r c P := by
    obtain ⟨j,l,e⟩ := h.step i s
    have := gt (i+1)
    refine ⟨t (i+1)-j,by omega,?_⟩
    unfold piece
    conv => lhs; rw [show t (i+1) = j+(t (i+1)-j) by omega,ATSStack.Program.runFrom_add,e]
  refine ⟨fun i => (g i).choose,⟨by omega,fun i => (g i).choose_spec.1⟩,?_⟩
  cases N with
  | zero => omega
  | succ N =>
    have e (i : Nat) := (g i).choose_spec.2
    unfold sweep
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    simp only [Fin.val_zero,u,Fin.val_succ]
    exact congrArg (fun F : Fin N → Word => P w ++ (List.finRange N).flatMap F) (funext fun i => e i.val)

end ATL.Complexity.Marker
