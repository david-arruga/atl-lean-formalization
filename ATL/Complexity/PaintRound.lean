import ATL.Complexity.PaintCell

/-! A pass goes far enough to determine whether another digit exists.
The successor delimiter itself is left untouched. -/
namespace ATL.Complexity.PaintRound
open PairCell WidthPass MenuCarry DecisionLink TickPath PaintCell

variable (du : Bool) (m t : Bits) (v : Tape 3) (base top i j : Int) (s : Tape 3)

theorem call (lo : base ≤ j) (lt : j < i) (le : i ≤ top)
    (atV : v i = zero) (gap : ∀ a, j < a → a < i → v a = one)
    (same : ∀ a, base < a → a ≤ top → s a = v a)
    (bin : ∀ a, base < a → a ≤ top → v a = zero ∨ v a = one)
    (endCell : s j = if base < j then zero else guardCell)
    (stop : s (top+1) = stopCell) :
    Call (PaintCell.machine du (t i)) top (overlay du m t v base top i s)
      (2*(top-j).toNat+2) (decide (base < j)) top (overlay du m t v base top j s) := by
  let M := PaintCell.machine du (t i)
  let a := overlay du m t v base top i s
  let z := overlay du m t v base top j s
  let b := decide (base < j)
  have f : Path M ⟨0,top,a⟩ (top-i).toNat ⟨0,i,a⟩ := by
    apply PairMotion.descend top i le rfl
    intro k x y
    have e := same k (by omega) y
    have l : base < k := by omega
    rcases bin k l y with u | u
    · cases du <;> simp +decide [M,PaintCell.machine,a,overlay,u,e,l,y,x,unpack,PaintCell.mark,zero,CountControl.spent]
    · simp +decide [M,PaintCell.machine,a,overlay,u,e,unpack,zero,one]
  have w := PaintCell.write du m t v base top i j s
    ((same i (by omega) le).trans atV) atV (by omega) le lt gap
  have g : Path M ⟨1,i-1,z⟩ (i-1-j).toNat ⟨1,j,z⟩ := by
    apply PairMotion.descend _ _ (by omega) rfl
    intro k x y
    have e : (read (z k)).2.1 = one :=
      (projection ..).trans ((same k (by omega) (by omega)).trans (gap k x (by omega)))
    simp +decide [M,PaintCell.machine,e]
  have turnStep : Path M ⟨1,j,z⟩ 1 ⟨turn b,j+1,z⟩ := by
    apply InputCursor.unchanged (m := .right) rfl (show z j = _ from rfl)
    have e : (read (z j)).2.1 = _ := (projection ..).trans endCell
    by_cases h : base < j <;> simp +decide [M,PaintCell.machine,e,b,h,zero,one,guardCell]
  have r : Path M ⟨turn b,j+1,z⟩ (top+1-(j+1)).toNat ⟨turn b,top+1,z⟩ := by
    apply PairMotion.ascend _ _ (by omega) (by cases b <;> rfl)
    intro k x y
    have e : (read (z k)).2.1 = v k := (projection ..).trans (same k (by omega) (by omega))
    rcases bin k (by omega) (by omega) with u | u <;> cases b <;>
      simp +decide [M,PaintCell.machine,e,u,turn,stopCell,zero,one]
  have last : Path M ⟨turn b,top+1,z⟩ 1 ⟨done b,top,z⟩ := by
    have e : (read (z (top+1))).2.1 = stopCell := (projection ..).trans stop
    have cmd : M.transition (turn b) (z (top+1)) = ⟨done b,z (top+1),.left⟩ := by
      cases b <;> simp +decide [M,PaintCell.machine,turn,e]
    have p := InputCursor.unchanged (by cases b <;> rfl) (show z (top+1) = _ from rfl) cmd
    rw [show top+1+Motion.left.offset = top by simp [Motion.offset]; omega] at p
    exact p
  have total := join (join (join (join (join f w) g) turnStep) r) last
  rw [show (top-i).toNat+1+(i-1-j).toNat+1+(top+1-(j+1)).toNat+1 =
    2*(top-j).toNat+2 by omega] at total
  exact ⟨_,total,by change M.answer (done b) = some b; cases b <;> rfl⟩

end ATL.Complexity.PaintRound
