import ATL.Complexity.BooleanReturn

/-! Bind an atom port to one column of the indexed label table.
The port reads a single state and uses the atom identifier as a
fixed column for the duration of this call. -/
namespace ATL.Complexity.BooleanDispatch
open Encoding EndpointDirectory WordISA WordPath BooleanCode
open Instructions (Op)
variable {k q p : Nat} (d : Data q p) (s : RegionProgram.State)

def column : Op k p → IndexMemory.Bank
  | .atom a => fun j => if h : j < q then d.labels[j][a.val].toNat else 0
  | _ => WordRegion.zero

def kind : Op k p → Kind
  | .neg => .neg
  | .disj => .disj
  | _ => .atom

def args (q : Nat) (s : RegionProgram.State) : Args := ⟨0,0,q,s.mem.top,s.row⟩
def memory (o : Op k p) : Mem :=
  ⟨⟨column d o,WordRegion.zero⟩,WordRegion.blank,s.mem.ids,s.mem.bits,WordRegion.zero⟩

def localOp : Op k p → Prop
  | .atom _ | .neg | .disj => True
  | _ => False

def limit (q N : Nat) := N*q+N+1

variable (m : Nat) (u : IndexKernel.Input) (os : Array (Op k p))
  (o : Op k p)
local notation "A" => args q s
local notation "D" => memory d s o

theorem call (small : localOp o) (eq : ∀ h : s.row < os.size, os[s.row] = o)
    (ok : (RegionProgram.machine d m u os).legal (os.size*q+os.size) s)
    (bits : RegionHistory.Bits q s) :
    ∃ n ≤ 9*q+11, ∃ z, Path (cpu A (kind o)) (limit q os.size) (BooleanReturn.start D) n z ∧
      (cpu A (kind o)).halt z = true ∧
      BooleanReturn.output z = RegionInstruction.step d m u s.row s.mem o := by
  have lt : s.row < os.size := ok.1
  have l := Nat.mul_le_mul_right q lt
  rw [Nat.succ_mul] at l
  have ar := ok.2.2.2.1 lt
  rw [eq lt] at ar
  have v : Valid A D (kind o) (limit q os.size) := by
    refine ⟨?_,ok.2.2.1,?_,?_,ok.2.2.2.2,bits,?_⟩
    · cases o <;> first | exact ar | contradiction
    · change s.row+1 ≤ os.size*q+os.size+1; omega
    · change s.row*q+q ≤ os.size*q+os.size+1; omega
    · intro i hi
      change column d o i ≤ 1
      change i < q at hi
      cases o <;> first | exact Nat.zero_le _ | simp only [column,dif_pos hi]; exact NextOperand.bit _ (Nat.le_refl _)
  obtain ⟨n,h,z,l,stop,r⟩ := BooleanReturn.path A D _ v
  refine ⟨n,h,z,l,stop,r.trans ?_⟩
  have val : value A D (kind o) = RegionInstruction.value (RegionInstruction.compute d m u s.mem o) := by
    funext i
    cases o with
    | atom a =>
      have hi : i.val < q := i.isLt
      simp only [value,kind,memory,column,dif_pos hi,RegionInstruction.compute,RegionInstruction.value]
      cases d.labels[i.val][a.val] <;> rfl
    | neg | disj => rfl
    | _ => contradiction
  rw [val]
  cases o <;> first | rfl | contradiction

end ATL.Complexity.BooleanDispatch
