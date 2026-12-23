import ATL.Encoding.ArrivalCommonStackFloor

/-! Follow the single materialization tape through the front end
and both microsteps of the engine. A stationary transition counts. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open LinearOutput Physical

theorem idle (t : Physical.Tape) : Travel t 1 t := by
  have h := (Travel.refl (x := t)).push ⟨Physical.scan t,.stay⟩
  rwa [stay] at h

theorem engine (s : Engine.System) :
    Travel s.work.input 1 (Engine.pulse s).work.input := by
  unfold Engine.pulse
  dsimp only
  split
  · split
    · exact idle _
    · exact Travel.refl.push _
  · exact Travel.refl.push _

theorem front {n a} (M : Complexity.Machine n a) (s : Gate.System n a) :
    Travel s.back.work.input 1 (Gate.tick M s).back.work.input := by
  cases s with
  | mk q f b =>
    cases q with
    | engine => exact engine _
    | write => exact Travel.refl.push _
    | reject => exact idle _
    | check => simp only [Gate.tick]; split <;> exact idle _
    | seek => simp only [Gate.tick]; split <;> exact idle _
    | copy =>
      simp only [Gate.tick]
      split
      · exact Travel.refl.push _
      · exact idle _
      · exact idle _

theorem trace {n a} (M : Complexity.Machine n a) (s : Gate.System n a) (i : Nat) :
    Travel s.back.work.input i (Gate.run M i s).back.work.input := by
  induction i generalizing s with
  | zero => exact .refl
  | succ i ih =>
    rw [Gate.run,Nat.add_comm i 1]
    exact (front M s).trans (ih _)

theorem gate (g : Bare.Game) :
    Travel (place []) (Gate.time (Bare.attach g)) (place (Bare.encode (Bare.table g))) ∧
    (Bare.encode (Bare.table g)).length + 1 ≤ Gate.time (Bare.attach g) := by
  have h := trace Gate.reader (Gate.source (Bare.bits g)) (Gate.time (Bare.attach g))
  rw [(Bare.comparison g).2.2.1] at h
  exact ⟨h,stage_floor (original_plain g) h⟩

end ATL.Encoding.Listed.Forward.Common.Savings
