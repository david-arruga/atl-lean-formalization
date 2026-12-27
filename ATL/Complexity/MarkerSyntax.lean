import ATL.Complexity.SerialWriter

/-! SAT-027. Guard each universal modality. The global invariant ensures seriality among real vertices and rules out any return from a marker. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

def bit : F 1 := .atom 0
def real := both bit (ex bit)
def depth : Nat → F 1
  | 0 => both bit (.neg real)
  | i+1 => both (.neg bit) (ax (depth i))

def guardReal (f : F 1) := imp real f
def stable := both (guardReal (ex real)) (imp (.neg real) (ax (.neg real)))

def map : F p → F 1
  | .atom a => ex (depth (a.val+1))
  | .neg f => .neg (map f)
  | .disj f g => .disj (map f) (map g)
  | .next _ f => ax (guardReal (map f))
  | .always _ f => ag (guardReal (map f))
  | .until _ f g => .disj (map f) (map g)

def reduce (f : F p) := both real (both (ag stable) (map f))

theorem depthSmall (i : Nat) : Small (depth i) := by
  induction i <;> simp [depth,real,bit,both,ex,ax,Small, *]

theorem small (f : F p) : Small (reduce f) := by
  have a : Small (map f) := by
    induction f <;> simp only [map,ax,ag,ex,guardReal,imp,Small,depthSmall, *] <;>
      simp [real,bit,both,ex,ax,Small]
  simp [reduce,stable,guardReal,imp,real,bit,both,ex,ax,ag,Small,a]

end ATL.Complexity.Marker
