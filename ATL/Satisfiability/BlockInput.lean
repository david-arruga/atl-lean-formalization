import ATL.Satisfiability.BlockEquivalence
import ATL.Satisfiability.Input

/-! Indexed syntax with explicit coalition masks. Only the universal
tests use a fresh mask, always of the supplied width and all zero. -/
namespace ATL.Block.Input
variable {k p : Nat}
abbrev Tree (k : Nat) := InputFormula k 1
def mask (k : Nat) := Vector.replicate k false
def both (f g : Tree k) : Tree k := .neg (.disj (.neg f) (.neg g))
def guard (f g : Tree k) : Tree k := .disj (.neg f) g
def letter : Tree k := .atom 0
def boundary : Tree k := both letter (.next (mask k) letter)
def steps (v : Vector Bool k) (f : Tree k) : Nat → Tree k
  | 0 => f
  | i+1 => .next v (steps v f i)
def check : Nat → Tree k
  | 0 => boundary
  | i+1 => both (.neg boundary) (.next (mask k) (check i))
def root (d : Nat) : Tree k :=
  both boundary (.always (mask k) (guard boundary (.next (mask k) (check d))))

def map : InputFormula k p → Tree k
  | .atom a => both boundary (steps (mask k) letter (slot a))
  | .neg f => both boundary (.neg (map f))
  | .disj f g => both boundary (.disj (map f) (map g))
  | .next c f => both boundary (steps c (map f) (width p))
  | .always c f => both boundary (.always c (guard boundary (map f)))
  | .until c f g => both boundary (.until c (guard boundary (map f)) (map g))

def out (f : InputFormula k p) := both (root (2*p+2)) (map f)

theorem members : InputFormula.members (mask k) = empty := by
  funext a
  simp [InputFormula.members,mask,empty]

theorem conjunction (f g : Tree k) : (both f g).decode = .conj f.decode g.decode := rfl
theorem implication (f g : Tree k) : (guard f g).decode = .imp f.decode g.decode := rfl
theorem marked : (boundary (k:=k)).decode = mark := by
  rw [boundary,conjunction,InputFormula.decode,members]; rfl

theorem repeated (v : Vector Bool k) (f : Tree k) (d : Nat) :
    (steps v f d).decode = xs (InputFormula.members v) f.decode d := by
  induction d <;> simp [steps,xs,InputFormula.decode, *]

theorem checked (d : Nat) : (check (k:=k) d).decode = schedule d := by
  induction d <;> simp only [check,schedule,conjunction,InputFormula.decode,marked,members, *]

theorem rooted (d : Nat) : (root (k:=k) d).decode = frame d := by
  simp only [root,frame,law,conjunction,implication,marked,InputFormula.decode,members,checked]

theorem mapped (f : InputFormula k p) : (map f).decode = code f.decode := by
  induction f <;>
    simp only [map,conjunction,implication,repeated,marked,InputFormula.decode,members,code, *]
  rfl

theorem exactTree (f : InputFormula k p) : (out f).decode = translate f.decode := by
  rw [out,conjunction,rooted,mapped]; rfl

theorem correct (f : InputFormula k p) : FiniteSatisfiable (out f).decode ↔
    FiniteSatisfiable f.decode := by rw [exactTree,equivalent]

end ATL.Block.Input
