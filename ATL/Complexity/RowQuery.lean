import ATL.Complexity.MaskPass

/-! A local query on two fresh menus, a contiguous reversed mask
and the successor truth stream. Initially all mask bits are clear. -/
namespace ATL.Complexity.RowQuery
open Encoding MenuLayout MaskRound DecisionLink DecisionSeq PairCell DigitAgreement

abbrev machine := follow (MaskPass.machine id)
  (BooleanLink.machine (fun b _ => b) SearchMachine.machine (MaskPass.machine (fun _ => false)))

def cost (k D E : Nat) := MaskPass.cost k D + (SearchMachine.cost D E + MaskPass.cost k D)

variable {k : Nat} (d : Menus k) (c : Fin k → Bool) (f : Nat → Bool)
  (l r z : WidthControl.Strip)

def board : PaintBoard.Board k :=
  ⟨d,l,r,WheelIndex.tailBits d f z 0⟩

theorem size : (mask c).length = k := by simp [mask]

def setup : SearchTape.Setup d c where
  l := l
  r := WheelControl.row [] (mask c) r
  suffix := z
  m := MaskPass.marks (board d f l r z) (mask c)
  mask := MaskStencil.covers _ _ _ (by rw [MenuGeometry.length,size])

def input := MaskPass.initial (board d f l r z) (mask c) MaskStencil.clear

theorem entered :
    let a := board d f l r z
    MaskPass.initial a (mask c) (MaskPass.marks a (mask c)) =
      SearchTape.outer (setup d c f l r z) f (fresh d) := by
  have e := (MenuOrdinal.reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at e
  rw [SearchTape.outer,SearchTape.atPair,e]
  rfl

theorem call (pos : 0 < k) :
    let s := input d c f l r z
    ∃ t ≤ cost k (width d) (entries d), Call machine (MenuCall.pos l d) s t
      (RankPredecessor.search d c f) (MenuCall.pos l d) s := by
  obtain ⟨t,a,p⟩ := MaskPass.install (board d f l r z) (mask c) pos (size c)
  obtain ⟨u,b,q⟩ := SearchMachine.search (setup d c f l r z) f
  obtain ⟨v,e,g⟩ := MaskPass.erase (board d f l r z) (mask c) pos (size c)
  have eq := entered d c f l r z
  dsimp only at eq
  rw [eq] at p g
  exact ⟨_,Nat.add_le_add a (Nat.add_le_add b e),
    pass p (BooleanLink.call (fun b _ => b) q g)⟩

theorem maskCost {D N : Nat} (le : k ≤ N) (h : D ≤ N) :
    MaskPass.cost k D ≤ 10*(N+2)^2 := by
  have a := Nat.mul_le_mul (Nat.le_trans le (Nat.le_add_right N 2))
    (show PaintLoop.unitCost k D ≤ 5*(N+2) by unfold PaintLoop.unitCost; omega)
  rw [Nat.mul_left_comm,← Nat.pow_two] at a
  unfold MaskPass.cost
  omega

theorem bound {D E N : Nat} (le : k ≤ N) (h : D ≤ N) (g : E ≤ N) :
    cost k D E ≤ 20*(N+2)^3 := by
  have a := maskCost le h
  have b := SearchBounds.limit h g
  have p := Nat.mul_le_mul_left ((N+2)^2) (show 2 ≤ N+2 by omega)
  rw [← Nat.pow_succ,Nat.mul_comm _ 2] at p
  change 2*(N+2)^2 ≤ (N+2)^3 at p
  unfold cost
  omega

end ATL.Complexity.RowQuery
