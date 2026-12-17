import ATL.Complexity.SATAdapterView

/-! The saved component stores the profile workspace together with
a guard board seeded by the same digit strip. A size operation can
change the workspace. A guard operation sees it as passive data. -/
namespace ATL.Complexity.SATAdapterBridge
open SATAdapterCodec SATMatrixTape DecisionLink

abbrev A := SATProfileBuild.alphabet
abbrev G := SATGuardTape.width
abbrev P := TrackProduct.size 0 A
def empty : Tape 0 := fun _ => .blank
def guardData : Code P G D := wide (by decide)
def guardView :=
  SATAdapterView.codec SATAdapterTape.reverseView guardData (wide (by decide))

def seed (u : Symbol A) : Symbol G :=
  let v := (TrackProduct.read SATProfileField.small 1 u).1
  let d := (TrackProduct.read 1 1 v).1
  TrackProduct.pack (.blank : Symbol 1) (TrackProduct.pack d (.blank : Symbol SATDigitLayout.E))

def sizeData : Code 0 A D where
  put x u := guardData.put (TrackProduct.pack x u) (seed u)
  get z := TrackProduct.read 0 A (guardData.get z).1
  law x u := by rw [guardData.law]; exact TrackProduct.unpack x u

def sizeView := SATAdapterView.codec (TrackProduct.plain W A) sizeData (wide (by decide))

def saved (u : Tape A) := SATAdapterCodec.joinTape sizeData empty u
def contextTape (u : Tape A) := TrackProduct.tape empty u

theorem size_board (s : SATMatrixTape.Row) (u : Tape A) :
    joinTape sizeView empty (SATSizeLayout.board s u) = board (saved u) s :=
  SATAdapterView.board (TrackProduct.plain W A) sizeData (wide (by decide)) s u empty

theorem guard_board (s : SATMatrixTape.Row) (u : Tape G) (v : Tape A) :
    joinTape guardView (contextTape v) (SATAdapterTape.board u s) =
      board (joinTape guardData (contextTape v) u) s :=
  SATAdapterView.board SATAdapterTape.reverseView guardData (wide (by decide)) s u (contextTape v)

theorem blank : saved (fun _ => .blank) = SATMatrixLayout.zero := by
  funext i; rfl

theorem output (n w i : Nat) :
    let v := SATProfileBuild.output n w i
    saved v = joinTape guardData (contextTape v)
      (SATAdapterBoot.bare (SATProfileStrip.frame [] [] w (SATProfileStrip.code w n i))) := by
  have e : SATProfileAppend.ready [] = fun _ => .blank := by
    funext l
    simp [SATProfileAppend.ready,TapeView.tape]
    cases l.toNat <;> simp
  have z : SATAdapterMask.field [] = fun _ => .blank := by
    funext l; simp [SATAdapterMask.field]
  funext l
  simp only [saved,joinTape,sizeData,contextTape,seed,SATProfileBuild.output,SATProfileRepeat.bind,
    TrackProduct.joinTape,TrackProduct.plain,TrackProduct.tape,TrackProduct.unpack,
    SATAdapterBoot.bare,e,z]
  rfl

end ATL.Complexity.SATAdapterBridge
