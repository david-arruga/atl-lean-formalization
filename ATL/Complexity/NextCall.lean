import ATL.Complexity.NextVectors

/-! Enter X with the index of the next fresh row and a nonempty
stack of live references. On return replace its top reference.
The height remains unchanged. -/
namespace ATL.Complexity.NextCall
open WordISA NextCode WordPath IndexMemory
variable (a : Args) (m : Mem) (T : Fin a.q → Bool)

def addr := m.ids (a.top-1)*a.q
def dest := a.row*a.q

structure Ready (B : Nat) : Prop where
  live : 0 < a.top
  depth : a.top ≤ a.row
  row : a.row ≤ B
  count : a.q ≤ a.n
  size : a.n ≤ B
  edges : a.e ≤ B
  slot : m.ids (a.top-1) < a.row
  space : dest a+a.q ≤ B
  child : ∀ i : Fin a.q, m.bits (addr a m+i.val) = (T i).toNat

def init : Config := ⟨.entry,zero,m⟩
def regs : File := ⟨a.n,a.top-1,0,0,0,addr a m,dest a⟩

variable {B : Nat} (h : Ready a m T B)
include h

theorem one : 1 ≤ B := by have := h.live; have := h.depth; have := h.row; omega

theorem earlier : addr a m+a.q ≤ dest a := by
  have e := Nat.mul_le_mul_right a.q h.slot
  rw [Nat.succ_mul] at e
  exact e

theorem pass : NextOperand.Reads a m true (SparseSolve.target T) (addr a m) := by
  intro i
  simp only [if_true,SparseSolve.target]
  split <;> rename_i e
  · exact h.child ⟨i.val,e⟩
  · rfl

theorem entry : Path (cpu a) B (init m) 5 ⟨.reset,regs a m,m⟩ := by
  have q := h.count
  have n := h.size
  have f := h.space
  have g := earlier a m T h
  have z := h.depth
  have r := h.row
  have s := h.slot
  have y := one a m T h
  have top : a.top ≤ B := by omega
  have j : a.top-1 ≤ B := by omega
  have l : m.ids (a.top-1) ≤ B := by omega
  have w : a.q ≤ B := by omega
  have b : addr a m ≤ B := by omega
  have d : dest a ≤ B := by omega
  exact .step rfl ⟨top,y,j⟩ (.step rfl ⟨j,l⟩
    (.step rfl ⟨l,w,b⟩ (.step rfl ⟨r,w,d⟩
      (.step rfl ⟨n,Nat.zero_le _,n⟩ (.refl _)))))

theorem leave (f : File) (u : Mem) :
    Path (cpu a) B ⟨.endPass false,f,u⟩ 3
      ⟨.done,{f with j := a.top-1},{u with ids := put u.ids (a.top-1) a.row}⟩ := by
  have := h.depth
  have := h.row
  have top : a.top ≤ B := by omega
  have j : a.top-1 ≤ B := by omega
  exact .step rfl trivial (.step rfl ⟨top,one a m T h,j⟩ (.step rfl ⟨j,h.row⟩ (.refl _)))

end ATL.Complexity.NextCall
