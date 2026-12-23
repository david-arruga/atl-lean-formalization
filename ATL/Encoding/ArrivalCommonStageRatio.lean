import ATL.Encoding.ArrivalCommonRatio

/-! Compare the time *after* Gate with the minimum length, on the same
input. The player factor is necessary for this implementation even
though the final marker sweep is within one tick of optimal travel. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open LinearOutput Wire.Pull.Project.Expand

def tailTicks (g : Bare.Game) :=
  1 + Writer.ticks (Bare.table g) + 1 + Marker.ticks (encode (compact g))

theorem split (g : Bare.Game) :
    Marker.time g = Gate.time (Bare.attach g) + tailTicks g := by
  unfold Marker.time Pipeline.time tailTicks
  omega

theorem bounds (g : Bare.Game) :
    let D := (Bare.encode (Bare.table g)).length
    2*D ≤ tailTicks g ∧ tailTicks g ≤ 76*D := by
  intro D
  have two : 2 ≤ (encode (compact g)).length := by rw [length]; omega
  have h := (Marker.saving _ two).2
  have u : LinearOutput.remaining g ≤ 76*D := (linear_tail g).2
  have l : 2*D ≤ Writer.ticks (Bare.table g) := Writer.read_bound _
  unfold LinearOutput.remaining at u
  unfold tailTicks
  omega

theorem relative (g : Bare.Game) (v : Word) (h : Minimum.Renamed g v) :
    tailTicks g ≤ 76*(g.players.val+2)*v.length := by
  apply Nat.le_trans (bounds g).2
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (upper g)
    (Nat.mul_le_mul_left _ ((Minimum.renamed_minimum g).2 v h)))

theorem diagonal_ticks (n : Nat) :
    let g := Full.exampleGame (n+1)
    g.players.val * (encode (compact g)).length ≤ 10*tailTicks g := by
  intro g
  have a : g.players.val*(encode (compact g)).length ≤
      20*(Bare.encode (Bare.table g)).length := diagonal_ratio n
  have b := (bounds g).1
  omega

theorem unbounded (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧
      Minimum.Renamed g (encode (compact g)) ∧
      C * Marker.ticks (encode (compact g)) < tailTicks g ∧
      Marker.time g = Gate.time (Bare.attach g) + tailTicks g := by
  let n := 20*C + cutoff
  let g := Full.exampleGame (n+1)
  let w := encode (compact g)
  have size : N g = 5*(n+1)+11 := (diagonal n).1
  have pos : 2 ≤ w.length := by unfold w; rw [length]; omega
  have less : Marker.ticks w ≤ 2*w.length := by unfold Marker.ticks; omega
  have p := Nat.mul_le_mul_left C less
  rw [← Nat.mul_assoc,Nat.mul_comm C 2,Nat.mul_assoc] at p
  have q : (n+2)*w.length ≤ 10*tailTicks g := diagonal_ticks n
  have r := Nat.mul_lt_mul_of_pos_right (show 20*C < n+2 by omega) (by omega : 0 < w.length)
  rw [Nat.mul_assoc] at r
  exact ⟨g,by omega,(Minimum.renamed_minimum g).1,show C * Marker.ticks w < tailTicks g by
    omega,split g⟩

end ATL.Encoding.Listed.Forward.Common.Savings
