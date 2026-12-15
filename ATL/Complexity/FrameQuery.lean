import ATL.Complexity.CloneCall

/-! The second menu window starts and ends blank. The input
contains one menu, a reversed mask and a truth bit per successor. -/
namespace ATL.Complexity.FrameQuery
open Encoding MaskStencil MaskRound DecisionLink DecisionSeq PairCell DigitAgreement
  MenuLayout PaintBoard

abbrev machine := follow (MenuClone.machine false)
  (BooleanLink.machine (fun b _ => b) RowQuery.machine (MenuClone.machine true))

def cost (k D E : Nat) := (2*D+2)+(RowQuery.cost k D E+(2*D+2))

variable {k : Nat} (a : Board k) (w : Word)

def empty := CloneCall.vacant clear (wheel a [] w) (data a) (base a) (top a)

theorem copy (erase : Bool) :
    Call (MenuClone.machine erase) (top a)
      (if erase then MaskPass.initial a w clear else empty a w)
      (2*width a.d+2) true (top a)
      (if erase then empty a w else MaskPass.initial a w clear) := by
  let r := WheelControl.row [] w a.r
  obtain ⟨h,z⟩ := LeftWindow.menu (ready a) a.l r
  have g := ((LeftWindow.append ..).mp h).2
  rw [PaintBoard.size,LeftWindow.Has] at g
  have y := CloneCall.call clear (wheel a [] w) (data a) (base a) (top a) erase
    (by unfold base; omega) g.1 z
    (fun j l u => by
      change MenuCall.frame a.l (fresh a.d) r j = _ ∨ MenuCall.frame a.l (fresh a.d) r j = _
      rw [equal a r j l u]
      exact binary a j l u) (equal a r)
  rw [show (top a-base a).toNat = width a.d by unfold base; omega] at y
  exact y

variable (d : Menus k) (c : Fin k → Bool) (f : Nat → Bool)
  (l r z : WidthControl.Strip)

def input := empty (RowQuery.board d f l r z) (mask c)

theorem search (pos : 0 < k) :
    let s := input d c f l r z
    ∃ t ≤ cost k (width d) (entries d), Call machine (MenuCall.pos l d) s t
      (RankPredecessor.search d c f) (MenuCall.pos l d) s := by
  let board := RowQuery.board d f l r z
  have p := copy board (mask c) false
  have g := copy board (mask c) true
  obtain ⟨u,h,q⟩ := RowQuery.call d c f l r z pos
  exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add h (Nat.le_refl _)),
    pass p (BooleanLink.call (fun b _ => b) q g)⟩

theorem bound {N D E : Nat} (le : k ≤ N) (h : D ≤ N) (g : E ≤ N) :
    cost k D E ≤ 21*(N+2)^3 := by
  have a := RowQuery.bound le h g
  have b : 4*N+4 ≤ (N+2)^3 := by
    have e : 4 ≤ (N+2)^2 := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
    have p := Nat.mul_le_mul_right (N+2) e
    rw [← Nat.pow_succ] at p
    change 4*(N+2) ≤ (N+2)^3 at p
    omega
  unfold cost
  omega

end ATL.Complexity.FrameQuery
