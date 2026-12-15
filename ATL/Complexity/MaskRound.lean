import ATL.Complexity.MaskStream

/-! The two guard transitions close the round trip. The comparison
reads exactly twice the window length plus two cells on either answer. -/
namespace ATL.Complexity.MaskRound
open Encoding Block PairCell MaskControl MaskStream LeftWindow MenuLayout
  MenuCarry MenuSweep DecisionLink TickPath

variable {i : Int} {s : Tape 72} {n : Nat} {b active : Bool}

theorem finish (h : Segment s i n machine.start (scan b active))
    (guard : (read (s (i-n))).2.1 = guardCell)
    (stop : (read (s (i+1))).2.1 = stopCell) :
    Call machine i s (2*n+2) b i s := by
  have turn : Path machine ⟨scan b active,i-n,s⟩ 1 ⟨ret b,i-n+1,s⟩ := by
    apply InputCursor.unchanged (m := .right) _ (show s (i-n) = _ from rfl)
    · cases b <;> cases active <;> simp +decide [machine,scan,guard,ret]
    · cases b <;> cases active <;> rfl
  have last : Path machine ⟨ret b,i+1,s⟩ 1 ⟨MaskControl.halt b,i,s⟩ := by
    have e : machine.transition (ret b) (s (i+1)) = ⟨MaskControl.halt b,s (i+1),.left⟩ := by
      cases b <;> simp +decide [machine,ret,stop,MaskControl.halt]
    have p := InputCursor.unchanged (by cases b <;> rfl) (show s (i+1) = _ from rfl) e
    rw [show i+1+Motion.left.offset = i by simp [Motion.offset]; omega] at p
    exact p
  rw [show 2*n+2 = n+1+n+1 by omega]
  exact ⟨MaskControl.halt b,join (join (join h.down turn) (h.up b)) last,by cases b <;> rfl⟩

theorem window (m : Bits) {u v : Tape 3} {ds es : Digits}
    (same : reset ds = reset es)
    (a : Has u i (marks ds ++ [guardCell])) (z : u (i+1) = stopCell)
    (g : Has v i (marks es)) :
    Call machine i (tape m u v) (2*(marks ds).length+2)
      (DigitAgreement.check (flags m i ds) ds es) i (tape m u v) := by
  rw [LeftWindow.append,Has] at a
  obtain ⟨last,h⟩ := MaskStream.run m ds es same a.1 g true false
  rw [Bool.true_and] at h
  exact finish h (by rw [tape,unpack,a.2.1]) (by rw [tape,unpack,z])

variable {k : Nat} {d : Menus k} {ds es : Digits}
def width (d : Menus k) := ((positive.seq k).bits d).length
def framed (l r : WidthControl.Strip) (m : Bits) (ds es : Digits) :=
  tape m (MenuCall.frame l ds r) (MenuCall.frame l es r)

theorem compare (m : Bits) (l r : WidthControl.Strip) (a : Ready d ds) (g : Ready d es)
    (c : Fin k → Bool) (mask : flags m (MenuCall.pos l d) (fresh d) = DigitAgreement.mask c) :
    let i := MenuCall.pos l d
    let s := framed l r m ds es
    Call machine i s (2*width d+2) (RankAgreement.agrees d c (MenuOrdinal.value ds)
      (MenuOrdinal.value es)) i s := by
  obtain ⟨h,z⟩ := menu a l r
  have p := window m (a.trans g.symm) h z ((LeftWindow.append ..).mp (menu g l r).1).1
  rw [(bound a).2.2,fixed a,mask,DigitAgreement.correct c a g] at p
  exact p

end ATL.Complexity.MaskRound
