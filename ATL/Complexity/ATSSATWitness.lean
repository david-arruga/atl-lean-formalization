import ATL.Complexity.ATSClauseClock
import ATL.Encoding.GuardedCube

/-! MC-011. The SAT language used by the oracle has a direct
binary witness. One bit per occurrence suffices even for long and
repeated names. Reading the first occurrence enforces consistency.
An exhaustive responder below is for execution, not a cheap oracle. -/
namespace ATL.Complexity.ATSSAT
open Encoding Guarded ATSClauses
variable {m n : Nat} (x : Instance m n)

def test (v : Fin m → Bool) : Bool :=
  (List.finRange n).all fun j => (List.finRange 3).any fun i =>
    v (x.clause j i).1 == (x.clause j i).2

theorem test_iff (v : Fin m → Bool) :
    test x v = true ↔ ∀ j, matchesSign (x.clause j) (values x v j) := by
  simp only [test,List.all_eq_true,List.any_eq_true,List.mem_finRange,beq_iff_eq,
    true_and,forall_const,matchesSign,ATSClauses.values]

def solve (w : Word) : Bool :=
  match (Binary.parse w).out with
  | none => false
  | some [] => true
  | some (c :: f) =>
    let g := Binary.pack (c :: f) (Nat.succ_pos _)
    (Cube.vertices (Binary.names (c :: f)).length).any (test g.out)

theorem solve_iff (w : Word) : solve w = true ↔ Binary.Yes w := by
  rw [Binary.yes_iff]
  unfold solve
  cases e : (Binary.parse w).out with
  | none => simp
  | some f =>
    simp
    cases f with
    | nil => simp [Binary.sat_nil]
    | cons c f =>
      rw [← Binary.pack_sat (c :: f) (Nat.succ_pos _)]
      simp only [List.any_eq_true,Cube.vertices_mem,true_and,test_iff,Satisfiable]
      rfl

/-- Short words can be padded with false bits. A long word may
be truncated after one bit per allocated variable. -/
def assignment (m : Nat) (a : Array Bool) : Fin m → Bool :=
  fun i => a[i.val]?.getD false

theorem realizes (v : Fin m → Bool) (N : Nat) (h : m ≤ N) :
    ∃ z : Word, z.length = N ∧ assignment m z.toArray = v := by
  refine ⟨List.ofFn (fun i : Fin N => if e : i.val < m then v ⟨i.val,e⟩ else false),
    List.length_ofFn,?_⟩
  funext i
  have b := Nat.lt_of_lt_of_le i.isLt h
  simp [assignment,b,i.isLt]

/-- Load the certificate once. Allow eight units per bit for
length, copying and storage. Each indexed clause test uses
three reads of the literal pair and at most three bit probes.
Include an allowance for fresh traversals of the name list in
the fallback bounds check at all three literal sites. -/
def instanceCheck (a : Array Bool) : Bill Bool :=
  ⟨test x (assignment m a),64*n+12*m*n+16⟩

def check (w z : Word) : Bill Bool :=
  let v := Binary.parse w
  let t := match v.out with
    | none => (⟨false,1⟩ : Bill Bool)
    | some [] => ⟨true,1⟩
    | some (c :: f) =>
      let g := Binary.pack (c :: f) (Nat.succ_pos _)
      let r := instanceCheck g.out z.toArray
      ⟨r.out,r.cost+g.cost⟩
  ⟨t.out,v.cost+t.cost+8*z.length+12⟩

end ATL.Complexity.ATSSAT
