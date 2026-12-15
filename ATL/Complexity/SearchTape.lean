import ATL.Complexity.BooleanLink

/-! A candidate frame and a reply frame sharing one head. Only the
reply track contains the truth stream. Its offset is the reply rank. -/
namespace ATL.Complexity.SearchTape
open Encoding MenuLayout MenuSweep MenuOrdinal PairCell MaskRound DecisionLink

variable {k : Nat}
structure Setup (d : Menus k) (c : Fin k → Bool) where
  l : WidthControl.Strip
  r : WidthControl.Strip
  suffix : WidthControl.Strip
  m : Bits
  mask : MaskStream.flags m (MenuCall.pos l d) (fresh d) = DigitAgreement.mask c

variable {d : Menus k} {c : Fin k → Bool} (a : Setup d c) (f : Nat → Bool)

def head := MenuCall.pos a.l d
def frame (ds es : Digits) (j : Nat) :=
  tape a.m (MenuCall.frame a.l ds a.r) (MenuCall.frame a.l es (WheelIndex.tailBits d f a.suffix j))
def atPair (ds es : Digits) := frame a f ds es (value es)
def moved (ds es : Digits) := frame a f ds es (value (result es))
def outer (ds : Digits) := atPair a f ds (fresh d)

abbrev test := BooleanLink.machine (fun b t => !b || t) MaskControl.machine
  (PairLift.lift true WheelControl.machine)

variable {ds es : Digits}

theorem compare (x : Ready d ds) (y : Ready d es) :
    Call MaskControl.machine (head a) (atPair a f ds es) (2*width d+2)
      (DigitAgreement.check (DigitAgreement.mask c) ds es) (head a) (atPair a f ds es) := by
  obtain ⟨h,z⟩ := LeftWindow.menu x a.l a.r
  have g := (LeftWindow.menu y a.l (WheelIndex.tailBits d f a.suffix (value es))).1
  have p := MaskRound.window a.m (x.trans y.symm) h z ((LeftWindow.append ..).mp g).1
  rw [(bound x).2.2,MaskStream.fixed x,a.mask] at p
  exact p

theorem visit (x : Ready d ds) (y : Ready d es) :
    Call test (head a) (atPair a f ds es) (2*width d+2+(2*value es+6))
      (!DigitAgreement.check (DigitAgreement.mask c) ds es || f (value es))
      (head a) (moved a f ds es) := by
  have h := WheelIndex.call f a.suffix a.l y
  exact BooleanLink.call _ (compare a f x y)
    (PairLift.call true a.m (MenuCall.frame a.l ds a.r) h)

theorem reply (ds : Digits) (y : Ready d es) :
    ∃ t ≤ 2*width d+3, Call (PairAdvance.advance true) (head a) (moved a f ds es) t
      (inc es).isSome (head a) (atPair a f ds (result es)) := by
  obtain ⟨t,l,p⟩ := MenuCall.step a.l (WheelIndex.tailBits d f a.suffix (value (result es))) y
  exact ⟨_,Nat.add_le_add_right l 1,PairAdvance.returnHead
    (PairLift.call true a.m (MenuCall.frame a.l ds a.r) p)⟩

theorem candidate (x : Ready d ds) :
    ∃ t ≤ 2*width d+3, Call (PairAdvance.advance false) (head a) (outer a f ds) t
      (inc ds).isSome (head a) (outer a f (result ds)) := by
  obtain ⟨t,l,p⟩ := MenuCall.step a.l a.r x
  exact ⟨_,Nat.add_le_add_right l 1,PairAdvance.returnHead (PairLift.call false a.m
    (MenuCall.frame a.l (fresh d) (WheelIndex.tailBits d f a.suffix (value (fresh d)))) p)⟩

end ATL.Complexity.SearchTape
