import ATL.Complexity.IndexedCost

/-! A finite indexed store for a fixed word instruction interface.
Clipping unused garbage is harmless because every live load checks
both its address and its value. Ports name distinct banks. -/
namespace ATL.Complexity.FinitePorts
open WordISA
abbrev Word (B : Nat) := Fin (B+1)
abbrev Store (B : Nat) := Port → Word B → Word B

def clip (B x : Nat) : Word B := ⟨min x B,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

theorem exactValue {B x : Nat} (h : x ≤ B) : (clip B x).val = x :=
  Nat.min_eq_left h

def restrict (B : Nat) (m : Mem) : Store B :=
  fun p i => clip B (m.bank p i.val)

def same : Port → Port → Bool
  | .key,.key | .value,.value | .head,.head | .degree,.degree | .link,.link
  | .item,.item | .ids,.ids | .bits,.bits | .tmp,.tmp => true
  | _,_ => false

variable {B : Nat}

theorem agrees (p r : Port) : same p r = true ↔ p = r := by
  cases p <;> cases r <;> simp [same]

def write (s : Store B) (p : Port) (j x : Word B) : Store B :=
  fun r i => if same p r && j == i then x else s r i

theorem frame (s : Store B) (p r : Port) (j x i : Word B) :
    write s p j x r i = if same p r = true ∧ j = i then x else s r i := by
  simp only [write,Bool.and_eq_true,beq_iff_eq]

theorem project (m : Mem) (p r : Port) (j x i : Nat) :
    (m.store p j x).bank r i = if same p r = true ∧ i = j then x else m.bank r i := by
  cases p <;> cases r <;> simp [Mem.store,Mem.bank,IndexMemory.put,same]

theorem store (m : Mem) (p : Port) {j : Nat} (h : j ≤ B) (x : Nat) :
    write (restrict B m) p (clip B j) (clip B x) = restrict B (m.store p j x) := by
  funext r i
  rw [frame]
  simp only [restrict,project]
  simp only [Fin.ext_iff,exactValue h,eq_comm (a := j)]
  split <;> rfl

theorem load (m : Mem) (p : Port) {j : Nat} (hj : j ≤ B) (hx : m.bank p j ≤ B) :
    (restrict B m p (clip B j)).val = m.bank p j := by
  rw [restrict,exactValue hj,exactValue hx]

end ATL.Complexity.FinitePorts
