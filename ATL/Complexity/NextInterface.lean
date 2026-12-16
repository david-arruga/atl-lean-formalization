import ATL.Complexity.NextResult

/-! Enter the program on an actual scheduler state. The live word
in the top slot points to an earlier row of canonical bits. -/
namespace ATL.Complexity.NextInterface
open WordISA NextCode WordPath IndexMemory NextCall NextExecution
variable (q m : Nat) (z : EndpointWriter.Output) (s : RegionProgram.State)

def args : Args := ⟨z.limit,2*m,q,s.mem.top,s.row⟩
def memory (r : Rows) (w : Bank) : Mem := ⟨z.mem,r,s.mem.ids,s.mem.bits,w⟩
def limit (N : Nat) := N*q+N+2*m

def invoke (r : Rows) (w : Bank) : RegionBank.Mem :=
  let a := args q m z s
  NextResult.stack a (run a (memory z s r w)).m

structure Live (N : Nat) : Prop where
  row : s.row < N
  depth : s.mem.top ≤ s.row
  present : 0 < s.mem.top
  slot : s.mem.ids (s.mem.top-1) < s.row
  bits : RegionHistory.Bits q s

variable {N : Nat} (r : Rows) (w : Bank)
local notation "A" => args q m z s
local notation "D" => memory z s r w

theorem ready (live : Live q s N) (cap : q ≤ z.limit) (size : z.limit ≤ 2*m) :
    Ready A D (RegionStack.peek s.mem) (limit q m N) := by
  have l := Nat.mul_le_mul_right q live.row
  rw [Nat.succ_mul] at l
  have b := live.row
  refine ⟨live.present,live.depth,?_,cap,?_,?_,live.slot,?_,?_⟩
  · change s.row ≤ N*q+N+2*m; omega
  · change z.limit ≤ N*q+N+2*m; omega
  · change 2*m ≤ N*q+N+2*m; omega
  · change s.row*q+q ≤ N*q+N+2*m; omega
  · intro i
    have e := Nat.mul_le_mul_right q live.slot
    rw [Nat.succ_mul] at e
    have lt : i.val < q := i.isLt
    have v := live.bits (s.mem.ids (s.mem.top-1)*q+i.val) (by omega)
    simp only [RegionStack.peek,RegionBank.get,addr,args,memory]
    generalize s.mem.bits _ = b at v ⊢
    have : b = 0 ∨ b = 1 := by omega
    rcases this with e | e <;> rw [e] <;> rfl

theorem cost (cap : q ≤ m) (size : z.limit ≤ 2*m) :
    fuel A ≤ 138*m+18 := by
  unfold fuel args
  dsimp
  omega

theorem call (live : Live q s N) (cap : q ≤ z.limit) (size : z.limit ≤ 2*m)
    (es : WorklistMap.Edges z.limit) (len : es.length = 2*m)
    (h : EndpointBanks.Holds z.mem es) :
    (∃ d ≤ fuel A, Path (cpu A) (limit q m N) (init D) d (run A D)) ∧
    invoke q m z s r w = RegionStack.push (RegionStack.pop s.mem) s.row
      (SparseEval.read (EndpointRegion.next (RegionStack.peek s.mem : Fin q → Bool) m z)) := by
  have v := ready q m z s r w live cap size
  obtain ⟨p,o,_⟩ := complete A D _ es v len h
  have e : EndpointRegion.next (RegionStack.peek s.mem : Fin q → Bool) m z =
      SparseNext.applyGraph (RegionStack.peek s.mem) es cap :=
    NextResult.reference A D _ es cap len h
  rw [e]
  exact ⟨p,NextResult.exactStack A D _ _ o live.present⟩

end ATL.Complexity.NextInterface
