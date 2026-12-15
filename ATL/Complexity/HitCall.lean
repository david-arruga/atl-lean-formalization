import ATL.Complexity.HitField

/-! Local physical production of a single hit from a fenced field.
The boundary setup and appending the answer still require callers. -/
namespace ATL.Complexity.HitCall
open Encoding RegionPass HitField AtomSite DecisionLink DecisionSeq

abbrev machine := follow LabelControl.machine RegionAnswer.answer

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (i : Fin q)

def cost := LabelLookup.ticks (top q) (HitField.left j) (indexWidth q) i.val+1

theorem call (pos : 0 < j) (cap : j ≤ w.length) (v : Word) (e : w.drop j = putIndex i v) :
    Call machine (top q) (tape w r j) (cost j i) (atS r i) (top q+i.val+1) (tape w r j) := by
  have lab (a : Int) (l : top q ≤ a) (u : a ≤ top q+i.val) :
      ∃ b, tape w r j a = .input b := by
    let z : Fin q := ⟨(a-top q).toNat,by omega⟩
    rw [← show top q+z.val = a by unfold z; dsimp; omega]
    exact ⟨_,bit w r j pos z⟩
  have p := LabelLookup.call (tape w r j) (top q) (HitField.left j) (codeword i) i.val
    (number i) (by unfold top HitField.left; omega) (clear w r j pos cap)
    (by rw [tape,RegionTape.write,if_pos rfl])
    (by rw [size,tape,RegionTape.write,if_neg (by omega),RegionTape.write,
          if_pos (by unfold HitField.left; omega)]; rfl)
    lab (digits w r j i v e)
  rw [size] at p
  have g : Call RegionAnswer.answer (top q+i.val) (tape w r j) 1 (atS r i)
      (top q+i.val+1) (tape w r j) := by
    have b := bit w r j pos i
    cases t : atS r i with
    | false => rw [t] at b; exact BitDispatch.zero _ b (stopped ..)
    | true => rw [t] at b; exact BitDispatch.one _ b (stopped ..)
  exact pass p g

theorem bound (N : Nat) (pos : 0 < j) (states : q ≤ N) (range : j+indexWidth q ≤ N) :
    cost j i ≤ 8*(N+2)^2 := by
  have p := LabelLookup.exactCost (top q) (HitField.left j) (indexWidth q) i.val
  have g := p (by unfold HitField.left top; omega)
  have a := Nat.mul_le_mul (show i.val+1 ≤ N+2 by omega)
    (show LabelCycle.time (top q) (HitField.left j) (indexWidth q) ≤ 6*(N+2) by
      unfold LabelCycle.time top HitField.left; omega)
  rw [Nat.mul_left_comm,← Nat.pow_two] at a
  have b : N+2 ≤ (N+2)^2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold cost
  omega

end ATL.Complexity.HitCall
