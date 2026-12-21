import ATL.Encoding.ArrivalTicketWriter

/-! Sum the first halts, excluding the functional caller. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Slices

def generation (rs : List (Part k p)) := (rs.map fun r => Layer.time r.menus).sum

def ticks (w : Word) : Nat :=
  match Slices.parse w with
  | none => 0
  | some y =>
    let u := (capacity y).val
    generation y.rows + elapsed u y.keys.val y.rows + MenuControl.elapsed u y.keys.val y.rows

theorem bounds (w : Word) :
    MenuControl.ticks w ≤ ticks w ∧ ticks w ≤ 132*w.length^3 + 35*w.length^2 + 6*w.length := by
  have g := (MenuControl.all_words w).2
  rw [MenuControl.ticks,Slices.parse_eq] at g
  rw [MenuControl.ticks,ticks,Slices.parse_eq]
  cases h : decodeGame w with
  | none => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | some x =>
    rw [h] at g
    have e := (decodeGame_iff ..).mp h
    have l : generation (parts x) ≤ Layer.budget w.length := by
      rw [e]
      simpa only [generation,parts,List.map_map,Function.comp_def,strip,Layer.total]
        using Layer.aggregate x
    have t := aggregate x
    rw [← e] at t
    unfold Layer.budget at l
    unfold budget at t
    simp only [Option.map_some,view] at g t ⊢
    omega

theorem sharp (n : Nat) :
    let w := encodeGame (Diagonal.game n)
    w.length^3 ≤ 15^3*ticks w :=
  Nat.le_trans (MenuControl.sharp n) (Nat.mul_le_mul_left _ (bounds _).1)

theorem rejection (w : Word) : writeWord w = none ↔ decodeGame w = none := by
  rw [same,Stack.rejection]

theorem success (w v : Word) (h : writeWord w = some v) :
    v.length ≤ 9*w.length^3 ∧ ticks w ≤ 132*w.length^3 + 35*w.length^2 + 6*w.length ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [same] at h
  obtain ⟨l,_,g⟩ := Stack.success w v h
  exact ⟨l,(bounds _).2,g⟩

end ATL.Encoding.Listed.Forward.Ticket
