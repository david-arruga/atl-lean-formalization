import ATL.Complexity.FrameExit

/-! Composition for an arbitrary field checker. The field contract
uses the reversible visited-bit window. All tape preparation, search
and cleanup costs are charged here. -/
namespace ATL.Complexity.TableRead
open Encoding Block DecisionSeq DecisionLink MenuCarry MenuSweep MenuLayout
open MenuCall FrameEntry BitSlot TableCycle TapeReader

variable {n : Nat} {M : Machine n 3} {k : Positive} {q B : Nat} {u w : Word} {d : Menus k.val}

abbrev machine (M : Machine n 3) :=
  follow (follow MenuFrame.machine (DecisionCycle.loop M carry)) FrameExit.machine

def budget (n b : Nat) := MenuFrame.cost n + (n+1)*(b+2*n+4) + (7*n+14)

theorem reject (M : Machine n 3) (B : Nat) (h : ∃ g, u = positive.bits k ++ g)
    (bad : RowFields.menus k.val w = none) :
    Reads (machine M) (u ++ w) u.length none (budget (u ++ w).length B) := by
  obtain ⟨t,le,j,v,p⟩ := MenuFrame.reject h bad
  exact ⟨t,by unfold budget; omega,j,v,fail _ (fail _ p)⟩

theorem bounded (q b a d w : Nat) (le : d+w ≤ a) :
    (w / indexWidth q + 1)*(b+2*d+4) ≤ (a+1)*(b+2*a+4) := by
  have := Nat.div_le_self w (indexWidth q)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem read (h : ∃ g, u = positive.bits k ++ g)
    (spec : Field M q d (context u) (window w) B w) :
    let s := u ++ (bits d ++ w)
    Reads (machine M) s u.length (RowScan.successors q (entries d) w) (budget s.length B) := by
  obtain ⟨t,le,p⟩ := MenuFrame.accept h d w
  obtain ⟨a,la,j,v,x,post⟩ := TableCycle.table spec
  rw [show window w w = WidthReturn.suffixCells w by simp [window]] at x
  have y := pass p x
  let s := u ++ (bits d ++ w)
  have room : (bits d).length+w.length ≤ s.length := by simp [s]
  have z := Nat.add_le_add le (Nat.le_trans la (bounded q B _ _ _ room))
  dsimp only
  cases e : RowScan.successors q (entries d) w with
  | none =>
    rw [e] at y
    exact ⟨_,Nat.le_trans z (Nat.le_add_right ..),j,v,fail _ y⟩
  | some r =>
    obtain ⟨rfl,rfl⟩ := post r e
    rw [e] at y
    obtain ⟨f,eq⟩ := (RowScan.successors_iff ..).mp e
    subst w
    let b := (tableBlock q d).bits f
    have fin := pass y (FrameExit.exit u d b r (FrameExit.nonempty q d f))
    have l := FrameExit.bound (bits d).length b.length r.length
    rw [List.length_append,← Nat.add_assoc] at room
    have lt := Nat.add_le_add z (Nat.le_trans l (Nat.add_le_add_right
      (Nat.mul_le_mul_left 7 room) 14))
    let g := u ++ (bits d ++ b)
    have len : g.length = u.length+(bits d).length+b.length := by simp [g,Nat.add_assoc]
    rw [← len] at fin
    exact TapeReader.success (u := g) (by simp [g,b]) (by simp [g]) lt fin

end ATL.Complexity.TableRead
