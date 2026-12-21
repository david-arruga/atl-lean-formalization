import ATL.Encoding.ArrivalFeedTicks

/-! Semantic and quantitative endpoint. The measured computation
starts from the prepared tapes and stops before final serialization. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices

theorem lower (d u b : Nat) (rs : List (Part k p)) :
    MenuControl.elapsed u b rs ≤ elapsed d u b rs := by
  induction rs generalizing b with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [MenuControl.elapsed,elapsed]
    apply Nat.add_le_add _ (ih _)
    have g := duration u b r
    unfold RowMachine.time RowMachine.setup skip at g
    unfold rowTime
    omega

theorem sharp (n : Nat) :
    let x := Diagonal.game n
    (encodeGame x).length^3 ≤ 15^3*time x := by
  intro x
  apply Nat.le_trans (MenuControl.sharp n)
  apply Nat.mul_le_mul_left
  rw [MenuControl.ticks,Slices.parse_eq,decodeGame_encode]
  exact Nat.le_succ_of_le (lower _ _ _ _)

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [same,← RowMachine.same,RowMachine.rejection]

theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel ∧
      after (2*time x) (install (start x)) = install (target x) ∧
      (∀ n, halted (after n (install (start x))).phase = true ↔ 2*time x ≤ n) ∧
      2*time x ≤ 264*w.length^3 + 100*w.length^2 + 64*w.length + 2 := by
  rw [same,← RowMachine.same] at h
  obtain ⟨l,_,x,t,ok,e,g,a,b,c,d⟩ := RowMachine.success w v h
  obtain ⟨s,f,m⟩ := physical x
  exact ⟨l,x,t,ok,e,g,a,b,c,d,s,f,by rw [e]; exact m⟩

end ATL.Encoding.Listed.Forward.Feed
