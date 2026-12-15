import ATL.Complexity.FieldBoundary

/-! No assumption about tags outside the field, including the cell
immediately to its left. That cell may itself be a one-bit field. -/
namespace ATL.Complexity.FieldPlan
open Encoding DecisionLink FieldCell FieldBoundary RegionPass

def edge (j q : Nat) : Int := (j+indexWidth q : Nat)
def prior (j : Nat) := HitField.left j

structure Window (q j : Nat) (a : Layer) : Prop where
  start : (a j).tag ≠ .plain
  stop : (a (edge j q)).tag ≠ .plain
  inside : ∀ i : Int, j < i → i < edge j q → (a i).tag = .plain
  leftFree : (a (prior j)).saved = none
  rightFree : (a (edge j q)).saved = none

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (a : Layer)

def base := tape a (HitField.source w r)
def cut := RegionTape.write (HitField.source w r) (edge j q) .blank
def saved := FieldBoundary.set a (HitField.source w r) (edge j q)
def half := swap a (HitField.source w r) (edge j q) .blank
def both := FieldBoundary.set (saved w r j a) (cut w r j) (prior j)
def ready := tape (both w r j a) (HitField.tape w r j)

theorem width (q j : Nat) : (j : Int) < edge j q := by
  have := indexWidth_pos q
  unfold edge; omega

theorem sep (q j : Nat) : prior j < j ∧ prior j < edge j q := by
  have := width q j
  unfold prior HitField.left; omega

theorem tagHalf (i : Int) : (read (half w r j a i)).1.tag = (a i).tag := by
  simp only [half,swap,tape,unpack,FieldBoundary.set]
  split <;> rfl

theorem leftUndo (h : Window q j a) :
    restore (ready w r j a (prior j)) = half w r j a (prior j) := by
  have ne : prior j ≠ edge j q := by have := sep q j; omega
  apply undo (saved w r j a) (cut w r j) (prior j) AtomRegister.fence
  · simp [saved,FieldBoundary.set,ne,h.leftFree]
  · rw [cut,RegionTape.write,if_neg ne]
    exact raw ..

theorem rightUndo (h : Window q j a) :
    restore (half w r j a (edge j q)) = base w r a (edge j q) :=
  undo _ _ _ _ h.rightFree (raw ..)

theorem away (i : Int) (ne : i ≠ prior j) : ready w r j a i = half w r j a i :=
  outside (saved w r j a) (cut w r j) (prior j) AtomRegister.fence i ne

theorem plain (i : Int) (ne : i ≠ prior j) (nz : i ≠ edge j q) :
    ready w r j a i = pack (a i) (HitField.source w r i) := by
  rw [away _ _ _ _ _ ne]
  exact outside _ _ _ _ _ nz

theorem dense (i : Int) (lo : HitField.top q ≤ i) (hi : i < j)
    (cap : j ≤ w.length) : ∃ b, HitField.source w r i = .input b := by
  unfold HitField.source
  split
  · rw [dif_pos (by unfold HitField.top at *; omega)]
    exact ⟨_,rfl⟩
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    rw [Machine.initialTape_get _ _ (by omega)]
    exact ⟨_,rfl⟩

theorem vacant : HitField.source w r (HitField.top q-1) = .blank := by
  simp [HitField.source,show HitField.top q-1 < 0 by unfold HitField.top; omega,
    show ¬ HitField.top q ≤ HitField.top q-1 by omega]

end ATL.Complexity.FieldPlan
