import ATL.Complexity.TrackProduct

/-! A guard and a stop suffice to expose exactly the menu cells.
The reversed mask to the right of the stop is left untouched. -/
namespace ATL.Complexity.MenuWindow
open DecisionLink TickPath MenuCarry Encoding

abbrev flag : Symbol 3 := .work 0

def machine (erase : Bool) : Machine 4 3 where
  start := if erase then 1 else 0
  answer p := if p == 3 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.left⟩
    else if p == 1 then
      if x == guardCell then ⟨2,x,.right⟩
      else ⟨1,if erase then .blank else flag,.left⟩
    else if x == stopCell then ⟨3,x,if erase then .stay else .left⟩
      else ⟨2,x,.right⟩

def marks (lo hi : Int) (mask : Word) (cut : Int) (erase : Bool) : Tape 3 := fun j =>
  if j = lo then guardCell else if j = hi then stopCell else
  if lo < j ∧ j < hi then (if decide (cut < j) == erase then .blank else flag)
  else Machine.initialTape mask (j-hi-1)

def layout (lo hi : Int) (mask : Word) (filled : Bool) : Tape 3 := fun j =>
  if j = lo then guardCell else if j = hi then stopCell else
  if lo < j ∧ j < hi then (if filled then flag else .blank)
  else Machine.initialTape mask (j-hi-1)

variable (lo hi : Int) (mask : Word) (erase : Bool)

theorem down (n : Nat) (lt : lo+n < hi) :
    Path (machine erase) ⟨1,lo+n,marks lo hi mask (lo+n) erase⟩ n
      ⟨1,lo,marks lo hi mask lo erase⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    let i := lo+((n+1 : Nat) : Int)
    have l : lo < i := by unfold i; omega
    have u : i < hi := lt
    have ne : marks lo hi mask i erase i ≠ guardCell := by
      cases erase <;> simp [marks,show i ≠ lo by omega,show i ≠ hi by omega,l,u,guardCell,flag]
    have e : (machine erase).tick ⟨1,i,marks lo hi mask i erase⟩ =
        ⟨1,lo+n,marks lo hi mask (lo+n) erase⟩ := by
      simp [Machine.tick,machine,ne,Motion.offset]
      refine ⟨by unfold i; omega,?_⟩
      funext j
      by_cases eq : j = i
      · subst j
        cases erase <;> simp [marks,show i ≠ lo by omega,show i ≠ hi by omega,l,u,
          show lo+n < i by unfold i; omega]
      · simp [marks,eq,show lo+n < j ↔ i < j by unfold i at *; omega]
    exact .cons rfl (by rw [e]; exact ih (by omega))

theorem up (n : Nat) (lt : lo+n < hi) :
    let s := layout lo hi mask (!erase)
    Path (machine erase) ⟨2,lo+1,s⟩ n ⟨2,lo+1+n,s⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    let i := lo+1+n
    let s := layout lo hi mask (!erase)
    have l : lo < i := by unfold i; omega
    have u : i < hi := by unfold i; omega
    have ne : s i ≠ stopCell := by
      cases erase <;> simp [s,layout,show i ≠ lo by omega,show i ≠ hi by omega,l,u,stopCell,flag]
    have a : Path (machine erase) ⟨2,i,s⟩ 1 ⟨2,i+Motion.right.offset,s⟩ :=
      InputCursor.unchanged rfl rfl (by simp [machine,ne])
    rw [show i+Motion.right.offset = lo+1+((n+1 : Nat) : Int) by simp only [i,Motion.offset]; omega] at a
    exact join (ih (by omega)) a

theorem call (gap : lo < hi) :
    let n := (hi-lo-1).toNat
    Call (machine erase) (if erase then hi-1 else hi) (layout lo hi mask erase)
      (2*n + if erase then 2 else 3) true (if erase then hi else hi-1)
      (layout lo hi mask (!erase)) := by
  let n := (hi-lo-1).toNat
  have eq : lo+n = hi-1 := by unfold n; omega
  have p := down lo hi mask erase n (by omega)
  have q := up lo hi mask erase n (by omega)
  have a : marks lo hi mask (hi-1) erase = layout lo hi mask erase := by
    funext j
    by_cases h : lo < j ∧ j < hi
    · cases erase <;> simp [marks,layout,h,show ¬ hi-1 < j by omega]
    · simp [marks,layout,h]
  have b : marks lo hi mask lo erase = layout lo hi mask (!erase) := by
    funext j
    by_cases h : lo < j ∧ j < hi
    · cases erase <;> simp [marks,layout,h]
    · simp [marks,layout,h]
  rw [eq,a,b] at p
  dsimp only at q
  rw [show lo+1+n = hi by omega] at q
  let s := layout lo hi mask (!erase)
  have g : Path (machine erase) ⟨1,lo,s⟩ 1 ⟨2,lo+1,s⟩ := by
    apply InputCursor.unchanged (m := .right) rfl rfl
    simp [machine,s,layout]
  let m := if erase then Motion.stay else Motion.left
  have f : Path (machine erase) ⟨2,hi,s⟩ 1 ⟨3,hi+m.offset,s⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [machine,s,layout,show hi ≠ lo by omega,m]
  have t := join (join (join p g) q) f
  cases erase
  · have h : Path (machine false) ⟨0,hi,layout lo hi mask false⟩ 1
        ⟨1,hi-1,layout lo hi mask false⟩ := by
      exact InputCursor.unchanged (m := .left) rfl rfl rfl
    have z := join h t
    rw [show 1+(n+1+n+1) = 2*n+3 by omega] at z
    exact ⟨3,z,rfl⟩
  · rw [show n+1+n+1 = 2*n+2 by omega] at t
    rw [show hi+m.offset = hi by simp [m,Motion.offset]] at t
    exact ⟨3,t,rfl⟩

end ATL.Complexity.MenuWindow
