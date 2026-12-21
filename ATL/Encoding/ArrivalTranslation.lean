import ATL.Encoding.ArrivalScanLower

/-! A single interface for the prepared writer, including rejection,
global semantic coverage and the scope of the traversal lower bound. -/
namespace ATL.Encoding.Listed.Forward.Generate

def write (w : Word) : Option Word := (report w).1.1.1

theorem same (w : Word) : write w = (Slices.report w).1 := by
  rw [write,erase,Tape.erase,Tags.same]

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [same,Slices.rejection]

theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧ events w ≤ 30*(w.length+1)^3 ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [same] at h
  exact ⟨(Slices.costs w).2.2.2 v h,combined w,Slices.endpoint w v h⟩

theorem sharp (cutoff : Nat) :
    ∃ w v, cutoff ≤ List.length w ∧ write w = some v ∧
      w.length^3 ≤ 15^3 * events w ∧ events w ≤ 30*(w.length+1)^3 := by
  let x := Diagonal.game cutoff
  let w := encodeGame x
  have lower : (report w).1.2.2 ≤ events w := by
    dsimp only [events]
    omega
  refine ⟨w,Shared.encode (Shared.pack x),?_,?_,?_,combined w⟩
  · unfold w x
    rw [Diagonal.input]
    omega
  · rw [same]
    exact (Slices.success x).2.2.2
  · exact Nat.le_trans (Tape.diagonal cutoff) (Nat.mul_le_mul_left _ lower)

end ATL.Encoding.Listed.Forward.Generate
