import ATL.Complexity.FlatHardness

/-! Check a property at every actual formula occurrence. Addresses
are the suffixes starting at its leading tag. Payloads are never visited. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def visit (P : Word → Prop) : Tree k p → Word → Prop
  | .atom a, r => P (putTree (.atom a : Tree k p) r)
  | .neg f, r => P (putTree (.neg f) r) ∧ visit P f r
  | .disj f g, r => P (putTree (.disj f g) r) ∧ visit P f (putTree g r) ∧ visit P g r
  | .next c f, r => P (putTree (.next c f) r) ∧ visit P f r
  | .always c f, r => P (putTree (.always c f) r) ∧ visit P f r
  | .until c f g, r => P (putTree (.until c f g) r) ∧ visit P f (putTree g r) ∧ visit P g r

theorem first {P : Word → Prop} {f : Tree k p} {r : Word} (h : visit P f r) :
    P (putTree f r) := by
  cases f <;> first | exact h | exact h.1

def sample (k p n s : Nat) (w : Word) (t : Nat) (P : Word → Prop) :=
  let v := scanner.runFrom (entry k p n s w) t
  (v.stacks .slots).isEmpty = true ∨ P (v.stacks .src)

def sweep (k p s : Nat) (w : Word) (N : Nat) (t : Nat → Nat) (P : Word → Prop) :=
  ∀ i : Fin N, sample k p i.val s w (t i.val) P

def clocked (w : Word) (N : Nat) (t : Nat → Nat) :=
  w.length ≤ N ∧ ∀ i, 2*w.length+1 ≤ t i

theorem shiftSweep {w r : Word} {d N : Nat} {t : Nat → Nat}
    (h : Token k p w d r) (s : Nat) (a : clocked w N t) (P : Word → Prop) :
    ∃ b, clocked r (N-1) b ∧
      (sweep k p (s+1) w N t P ↔ P w ∧ sweep k p (s+d) r (N-1) b P) := by
  have short := h.short
  obtain ⟨len,gt⟩ := a
  have y : scanner.Path (entry k p 0 (s+1) w) 1 (pos .done w 0 (s+1) k (indexWidth p) 0) := .step rfl
  have u : sample k p 0 (s+1) w (t 0) P ↔ P w := by
    unfold sample
    rw [scanner.stable y (b:=true) rfl (by have := gt 0; omega)]
    exact ⟨fun h => h.resolve_left Bool.false_ne_true,Or.inr⟩
  have g (i : Nat) : ∃ c, 2*r.length+1 ≤ c ∧
      (sample k p (i+1) (s+1) w (t (i+1)) P ↔ sample k p i (s+d) r c P) := by
    obtain ⟨j,l,e⟩ := h.step i s
    have := gt (i+1)
    refine ⟨t (i+1)-j,by omega,?_⟩
    unfold sample
    conv => lhs; rw [show t (i+1) = j+(t (i+1)-j) by omega,ATSStack.Program.runFrom_add,e]
  refine ⟨fun i => (g i).choose,⟨by omega,fun i => (g i).choose_spec.1⟩,?_⟩
  constructor
  · intro l
    exact ⟨u.mp (l ⟨0,by omega⟩),fun i => (g i.val).choose_spec.2.mp (l ⟨i.val+1,by omega⟩)⟩
  · rintro ⟨e,b⟩ ⟨_|i,hi⟩
    · exact u.mpr e
    · exact (g i).choose_spec.2.mpr (b ⟨i,by omega⟩)

end ATL.Complexity.FlatSAT
