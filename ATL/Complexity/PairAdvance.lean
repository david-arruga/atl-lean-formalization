import ATL.Complexity.PairLift

/-! Advance one of the two counters, signal overflow by false and
land at the original comparison head on both answers. -/
namespace ATL.Complexity.PairAdvance
open DecisionLink TickPath PairCell Encoding MenuLayout MenuSweep MaskRound

def go (b : Bool) : Fin 4 := if b then 0 else 1
def done (b : Bool) : Fin 4 := if b then 2 else 3

def back : Machine 4 72 where
  start := 0
  answer p := if p.val < 2 then none else some (p == 2)
  transition p x := ⟨done (p == 0),x,.left⟩

def restore {n : Nat} (M : Machine n 72) := link M back go

theorem returnHead {n : Nat} {M : Machine n 72} {i : Int} {s v : Tape 72} {b : Bool} {t : Nat}
    (h : Call M i s t b (i+1) v) : Call (restore M) i s (t+1) b i v := by
  have p : Path back ⟨go b,i+1,v⟩ 1 ⟨done b,i,v⟩ := by
    have q := InputCursor.unchanged (M := back) (p := go b) (q := done b) (m := .left)
      (by cases b <;> rfl) (show v (i+1) = _ from rfl) (by cases b <;> rfl)
    rw [show i+1+Motion.left.offset = i by simp [Motion.offset]; omega] at q
    exact q
  exact dispatch (K := go) h p (by cases b <;> rfl)

abbrev advance (rhs : Bool) := restore (PairLift.lift rhs MenuCarry.carry)

variable {k : Nat} {d : Menus k} {ds es : Digits} (l r : WidthControl.Strip) (m : Bits)

theorem candidate (h : Ready d ds) (es : Digits) :
    ∃ t ≤ 2*width d+3, Call (advance false) (MenuCall.pos l d) (framed l r m ds es) t
      (inc ds).isSome (MenuCall.pos l d) (framed l r m (result ds) es) := by
  obtain ⟨t,a,p⟩ := MenuCall.step l r h
  exact ⟨_,Nat.add_le_add_right a 1,returnHead (PairLift.call false m (MenuCall.frame l es r) p)⟩

theorem reply (h : Ready d es) (ds : Digits) :
    ∃ t ≤ 2*width d+3, Call (advance true) (MenuCall.pos l d) (framed l r m ds es) t
      (inc es).isSome (MenuCall.pos l d) (framed l r m ds (result es)) := by
  obtain ⟨t,a,p⟩ := MenuCall.step l r h
  exact ⟨_,Nat.add_le_add_right a 1,returnHead (PairLift.call true m (MenuCall.frame l ds r) p)⟩

end ATL.Complexity.PairAdvance
