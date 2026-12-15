import ATL.Complexity.BitRestore

/-! Complete guarded call for one-bit indices. Neither the preparation
nor the removal of the flanking cells is included in this contract. -/
namespace ATL.Complexity.GuardedTable
open Encoding Block DecisionLink DecisionSeq WidthControl WidthReturn MenuCarry MenuSweep
open MenuCall MenuLayout BitSlot BitTable BitRestore

def machine (two : Bool) := follow (DecisionCycle.loop (reader two) carry) clean

theorem quadratic (n d : Nat) :
    (n+1)*(2*n+2*d+7)+n+2 ≤ 4*(n+d+2)^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_comm d n,
    Nat.mul_left_comm n 2]
  omega

variable {k : Nat}

theorem complete (two : Bool) (d : Menus k) (l : Strip) (w : Word) :
    let out := RowScan.successors (states two) (entries d) w
    let s := frame l (fresh d) (suffixCells w)
    ∃ t ≤ 4*(w.length+((positive.seq k).bits d).length+2)^2, ∃ j v,
      Call (machine two) (pos l d+1) s t out.isSome j v ∧
        ∀ r, out = some r → j + r.length = pos l d+2+w.length ∧ v = s := by
  obtain ⟨t,le,j,v,a,post⟩ := BitTable.table two d l w
  have b := quadratic w.length ((positive.seq k).bits d).length
  rw [show window w w = suffixCells w by simp [window]] at a
  dsimp only
  cases e : RowScan.successors (states two) (entries d) w with
  | none =>
    rw [e] at a
    exact ⟨t,by omega,j,v,fail clean a,by simp⟩
  | some r =>
    obtain ⟨rfl,rfl⟩ := post r e
    rw [e] at a
    obtain ⟨f,h⟩ := (RowScan.successors_iff ..).mp e
    let u := (tableBlock (states two) d).bits f
    change w = u ++ r at h
    subst w
    have len := List.length_append (as := u) (bs := r)
    exact ⟨t+(1+u.length+1),by omega,_,_,pass a (restore d l u r),
      by intro x hx; cases hx; exact ⟨by omega,rfl⟩⟩

end ATL.Complexity.GuardedTable
