import ATL.Complexity.ATSOracle

/-! MC-011. Bottom-up evaluation on the ordinary six tagged
constructors. Both children of a disjunction are tabulated. All
temporal iterations read the previous mask rather than repeating
the recursive calculation. No enumeration of joint moves occurs. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (ask : Ask x)

abbrev Tree (x : Source) := InputFormula x.players.val x.atoms.val

def plain (v : Region x) : Report x := ⟨v,0,1⟩

def sequence (a b : Report x) : Report x :=
  ⟨b.out,a.calls+b.calls,a.work+b.work⟩

/-- Node dispatch and indexed access to stored labels, children
and coalition vectors. One Boolean sweep per node is reserved
even for nodes at which only seed initialization is needed. -/
def node (r : Report x) : Report x :=
  ⟨r.out,r.calls,r.work+(8*x.states.val+8)⟩

def top : Region x := Vector.ofFn fun _ => true

def evaluate : Tree x → Report x
  | .atom a =>
    node x (plain x (Vector.ofFn fun s => (x.rows s).labels[a.val]))
  | .neg f =>
    let r := evaluate f
    node x (sequence x r (plain x (Vector.ofFn fun s => !r.out[s.val])))
  | .disj f g =>
    let p := evaluate f
    let t := evaluate g
    node x (sequence x p (sequence x t
      (plain x (Vector.ofFn fun s => p.out[s.val] || t.out[s.val]))))
  | .next c f =>
    let r := evaluate f
    node x (sequence x r (rounds x ask c .step r.out 1))
  | .always c f =>
    let r := evaluate f
    node x (sequence x r (rounds x ask c (.keep r.out) (top x) x.states.val))
  | .until c f g =>
    let p := evaluate f
    let t := evaluate g
    node x (sequence x p (sequence x t
      (rounds x ask c (.reach p.out t.out) t.out x.states.val)))

/-- The extra operation is the final indexed read at the designated state. -/
def run : Report x :=
  let r := evaluate x ask x.formula
  ⟨r.out,r.calls,r.work+1⟩

/-- One predecessor batch for X, q batches for G and strong U. -/
def batches : Tree x → Nat
  | .atom _ => 0
  | .neg f => batches f
  | .disj f g => batches f + batches g
  | .next _ f => batches f + 1
  | .always _ f => batches f + x.states.val
  | .until _ f g => batches f + batches g + x.states.val

theorem evaluate_calls (f : Tree x) :
    (evaluate x ask f).calls = batches x f * x.states.val := by
  induction f <;>
    simp only [evaluate,node,sequence,plain,rounds_calls,batches, *,Nat.add_mul,
      Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.add_assoc]

theorem evaluate_work (f : Tree x) :
    (evaluate x ask f).work =
      f.decode.nodeCount * (8*x.states.val+9) + batches x f * roundWork x := by
  induction f <;>
    simp only [evaluate,node,sequence,plain,rounds_work,batches, *,InputFormula.decode,
      Formula.nodeCount,Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega

end ATL.Complexity.ATSOracle
