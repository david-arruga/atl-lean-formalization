import ATL.Complexity.MenuTraffic

/-! A prefix address identifies one occurrence. Strategic payloads
reference mask rows, independently of the order of evaluation. -/
namespace ATL.Complexity.PrefixImage
open Encoding
open Instructions (Op)
variable {k p : Nat}
open IndexMemory

structure Image where
  size : Nat
  tags : Bank
  data : Bank
  masks : Nat → Bank

def tag : Op k p → Nat
  | .atom _ => 0
  | .neg => 1
  | .disj => 2
  | .next _ => 3
  | .always _ => 4
  | .until _ => 5

def mask : Op k p → Option (Vector Bool k)
  | .next c | .always c | .until c => some c
  | _ => none

def payload (j : Nat) : Op k p → Nat
  | .atom a => a.val
  | .neg | .disj => 0
  | _ => j

def addr (n i : Nat) := n-1-i

def Cell (b : Image) (j : Nat) (o : Op k p) :=
  b.tags j = tag o ∧ b.data j = payload j o ∧
  ∀ c, mask o = some c → ∀ i : Fin k, b.masks j i.val = c[i.val].toNat

def Matches (b : Image) (os : Array (Op k p)) :=
  b.size = os.size ∧ ∀ i (h : i < os.size), Cell b (addr b.size i) os[i]

def Represents (b : Image) (f : InputFormula k p) :=
  b.size = (Instructions.code f).length ∧
  ∀ j (h : j < (Instructions.code f).length), Cell b j (Instructions.code f)[j]

theorem address {n i : Nat} (h : i < n) :
    addr n i < n ∧ addr n (addr n i) = i := by unfold addr; omega

theorem order (f : InputFormula k p) :
    (RegionRoot.code f).toList = (Instructions.code f).reverse := by
  simp [RegionRoot.code,SharedSchedule.order]

theorem matches_code {b : Image} {f : InputFormula k p} (h : Represents b f) :
    Matches b (RegionRoot.code f) := by
  have e : (RegionRoot.code f).size = (Instructions.code f).length := by
    rw [RegionRoot.length,Instructions.code_length]
  refine ⟨h.1.trans e.symm,?_⟩
  intro i hi
  have l : i < (Instructions.code f).length := by omega
  simp only [← Array.getElem_toList,order,List.getElem_reverse]
  rw [h.1,addr]
  exact h.2 _ (by omega)

theorem bind {b : Image} {j : Nat} {o : Op k p} (h : Cell b j o)
    (c : Vector Bool k) (e : mask o = some c) :
    (fun i : Fin k => b.masks j i.val == 1) = SparseEval.read c := by
  funext i
  rw [h.2.2 c e i]
  change (c[i.val].toNat == 1) = c[i.val]
  cases c[i.val] <;> rfl

end ATL.Complexity.PrefixImage
