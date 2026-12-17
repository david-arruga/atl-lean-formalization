import ATL.Complexity.SATDigitPointer

/-! Address arithmetic uses unary arguments for the field width,
player number, slot count and requested rank. The data track is passive
throughout address construction. -/
namespace ATL.Complexity.SATDigitLayout
open DecisionLink TrackProduct SATProfileRepeat SATProfileBuild SATProfileStrip

abbrev D := size alphabet 1
abbrev E := size D 1
abbrev width := size 1 E

def alongM : View 1 alphabet where
  put a b := @TrackProduct.pack alphabet 1 b a
  get z := (TrackProduct.read alphabet 1 z).swap
  law a b := by rw [unpack]; rfl

def alongJ : View 1 D where
  put a b := @TrackProduct.pack D 1 b a
  get z := (TrackProduct.read D 1 z).swap
  law a b := by rw [unpack]; rfl

def dataView : View E 1 where
  put a b := @TrackProduct.pack 1 E b a
  get z := (TrackProduct.read 1 E z).swap
  law a b := by rw [unpack]; rfl

def base (w a : Nat) (s : Strip) :=
  SATProfileRepeat.bind (SATProfileField.ready s w) a 0
def middle (w a m : Nat) (s : Strip) := SATProfileRepeat.bind (base w a s) m 0
def args (w a m j : Nat) (s : Strip) := SATProfileRepeat.bind (middle w a m s) j 0
def board (ds : List Nat) (w a m j : Nat) (s : Strip) :=
  tape (frame [] [] w ds) (args w a m j s)

def wrapA {q : Nat} (M : Machine q SATProfileField.small) := lift SATProfileBuild.view M
def wrapM {q : Nat} (M : Machine q alphabet) := lift alongM M
def wrapJ {q : Nat} (M : Machine q D) := lift alongJ M
def scratch {q : Nat} (M : Machine q 1) :=
  wrapJ (wrapM (wrapA (lift SATProfileField.view M)))
def extendM := SATProfileRepeat.machine (a := alphabet)
  (wrapM (wrapA (SATProfileField.push (.input false))))
def extendJ := SATProfileRepeat.machine (a := D) (scratch (SATProfileAppend.machine (.input false)))
def prepare := wrapJ (wrapM SATProfileBuild.machine)

variable (w a m j : Nat)
theorem init :
    ∃ t ≤ cost a w, Call prepare 0 (args w a m j []) t true 0
      (args w a m j (body w (code w a 0))) := by
  obtain ⟨_,ht,p⟩ := SATProfileBuild.call a w
  have eq : output a w 0 = base w a (body w (code w a 0)) := by
    have e : frame [] [] w (code w a 0) = SATProfileAppend.ready (body w (code w a 0)) :=
      SATProfileAppend.pad (.blank :: body w (code w a 0))
    rw [output,e]; rfl
  rw [eq] at p
  exact ⟨_,ht,TrackProduct.call alongJ (arg j 0) (TrackProduct.call alongM (arg m 0) p)⟩

theorem onScratch {q : Nat} {M : Machine q 1} {s u : Strip} {i l : Int} {t : Nat} {y : Bool}
    (h : Call M i (SATProfileAppend.ready s) t y l (SATProfileAppend.ready u)) :
    Call (scratch M) i (args w a m j s) t y l (args w a m j u) :=
  TrackProduct.call alongJ (arg j 0) (TrackProduct.call alongM (arg m 0)
    (TrackProduct.call SATProfileBuild.view (arg a 0)
      (TrackProduct.call SATProfileField.view (arg w 0) h)))

end ATL.Complexity.SATDigitLayout
