import ATL.Complexity.PairSweep

/-! A complete bit pair. The decreasing upper suffix and the growing
lower prefix have constant total length. -/
namespace ATL.Complexity.PairRound
open Encoding RegionTape StackTravel StripCursor TickPath DecisionLink PairSweep

def gap (a d : Word) := raw a ++ sep :: marks d

theorem gapLength (a d : Word) : (gap a d).length = a.length+1+d.length := by
  simp [gap,raw,TapeView.raw,marks]; omega

variable (f : Bool → Bool → Bool) (s : Tape 21)

theorem writePair (a d : Word) (xs : Strip) (b c : Bool) :
    let w := gap a d ++ .input c :: xs
    let v := gap a d ++ tagged (f b c) :: xs
    Path (machine f) ⟨seek b,origin (.input c :: xs),store s w⟩ 1
      ⟨5,origin (tagged (f b c) :: xs)-1,store s v⟩ := by
  have y := CellSweep.changeCell (M := machine f) (p := seek b) (q := 5)
    (m := .left) (y := tagged (f b c)) (by cases b <;> rfl)
    (point s (gap a d) xs (.input c)) (by cases b <;> rfl)
  rw [replace,show origin (.input c :: xs)+Motion.left.offset =
    origin (tagged (f b c) :: xs)-1 by simp [origin,Motion.offset]; omega] at y
  exact y

theorem returnLeft (base : clear s) (a d : Word) (xs : Strip) :
    let w := gap a d ++ xs
    Path (machine f) ⟨5,origin xs-1,store s w⟩ (a.length+1+d.length+1)
      ⟨0,origin w,store s w⟩ := by
  let w := gap a d ++ xs
  have h := backward s (gap a d) xs (M := machine f) (p := 5) rfl (by
    intro c m
    have ne : c ≠ .blank := by
      intro e
      subst c
      simp [gap,raw,TapeView.raw,sep,marks,tagged] at m
    cases c <;> first | contradiction | rfl)
  have z := InputCursor.unchanged (M := machine f) (p := 5) (q := 0)
    (m := .right) rfl (before s w base) rfl
  rw [show origin w-1+Motion.right.offset = origin w by simp [Motion.offset]] at z
  rw [← gapLength]
  exact join h z

def strip (a d b : Word) (xs : Strip) := raw a ++ sep :: (marks d ++ (raw b ++ xs))

theorem round (base : clear s) (a d b : Word) (xs : Strip) (u v : Bool) :
    let w := strip (u :: a) d (v :: b) xs
    let z := strip a (d ++ [f u v]) b xs
    Path (machine f) ⟨0,origin w,store s w⟩ (2*(a.length+1+d.length)+3)
      ⟨0,origin z,store s z⟩ := by
  let r := raw b ++ xs
  let y := Symbol.input v :: r
  let g := raw a ++ sep :: (marks d ++ y)
  have p := remove f s g base (.input u) (carry u) rfl
  have m := across f s a d y u
  have c := writePair f s a d r u v
  have z := returnLeft f s base a d (tagged (f u v) :: r)
  simp only [gap,List.append_assoc,List.cons_append] at c z
  have h := join (join (join p m) c) z
  rw [show 2*(a.length+1+d.length)+3 =
    1+(a.length+1+d.length)+1+(a.length+1+d.length+1) by omega]
  simp only [strip,marks,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
  exact h

end ATL.Complexity.PairRound
