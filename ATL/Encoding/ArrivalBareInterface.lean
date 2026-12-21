import ATL.Encoding.ArrivalBareTranslation

/-! The formula parameter of GameInput is observationally irrelevant to
the model interface. A fuel-bounded program needs only the supplied bits. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Engine

theorem independent (x : GameInput) (f : InputFormula x.players.val x.atoms.val) :
    let y := { x with formula := f }
    source y = source x ∧ result y = result x ∧ time y = time x ∧
      Measure.units y = Measure.units x := ⟨rfl,rfl,rfl,rfl⟩

theorem size (x : GameInput) : Measure.units x ≤ (source x).length := by
  have g := congrArg List.length (input x)
  rw [List.length_append,encodeGame_length,putTree_length,List.length_nil] at g
  have m : x.game.transitionCount ≤ Measure.mass x := by
    rw [GameBounds.count_eq]
    exact GameBounds.sum_mono _ _ _ (fun s => GameBounds.row_le _)
  unfold Measure.units
  unfold Measure.mass at m
  omega

def write (w : Word) : Word :=
  (execute (401*w.length^3) (boot w)).store.aux.input

theorem correct (x : GameInput) (v : Word) :
    write (source x ++ v) = result x ++ v := by
  have a : Measure.units x ≤ (source x ++ v).length := by
    rw [List.length_append]
    exact Nat.le_trans (size x) (Nat.le_add_right ..)
  have f := Nat.pow_le_pow_left a 3
  have b := Measure.cubic x
  have h : time x ≤ 401*(source x ++ v).length^3 := by omega
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le h
  rw [write,agrees,e,add,(execution x v).1,fixed (by rfl)]
  rfl

end ATL.Encoding.Listed.Forward.Bare
