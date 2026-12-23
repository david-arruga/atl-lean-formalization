import ATL.Encoding.ArrivalCommonGateFloor

/-! Any full plain materialization must cross the bit floor before
the following stage can begin. This lower bound does not apply to a
direct writer, a different representation or an arbitrary bisimulation. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open LinearOutput Physical Wire.Pull.Project.Expand

theorem plain_optimum (g : Bare.Game) :
    let w := Bare.encode (Bare.table g)
    Plain g w ∧ Travel (place []) (w.length+1) (place w) ∧
    ∀ v n, Plain g v → Travel (place []) n (place v) → w.length+1 ≤ n :=
  ⟨original_plain g,attainable _,fun _ _ ok h => stage_floor ok h⟩

theorem materialization (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧ Minimum.Renamed g (encode (compact g)) ∧
      ∀ v n, Plain g v → Travel (place []) n (place v) →
        C * Marker.ticks (encode (compact g)) < n := by
  let i := 40*C+cutoff
  let g := Full.exampleGame (i+1)
  let w := encode (compact g)
  have size : N g = 5*(i+1)+11 := (diagonal i).1
  refine ⟨g,by omega,(Minimum.renamed_minimum g).1,?_⟩
  intro v n ok h
  have bound := stage_floor ok h
  have a : (i+2)*w.length ≤ 20*(Bare.encode (Bare.table g)).length := diagonal_ratio i
  have pos : 2 ≤ w.length := by unfold w; rw [length]; omega
  have b := Nat.mul_le_mul_right w.length (show 40*C ≤ i+2 by omega)
  rw [Nat.mul_assoc] at b
  have c := Nat.mul_le_mul_left C (show Marker.ticks w ≤ 2*w.length by unfold Marker.ticks; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm C 2,Nat.mul_assoc] at c
  change C * Marker.ticks w < n
  omega

theorem clock (g : Bare.Game) :
    let D := (Bare.encode (Bare.table g)).length
    let L := (encode (compact g)).length
    let x := Marker.start (Bare.bits g)
    (∀ n, (Marker.after n x).phase = some .done ↔ Marker.time g ≤ n) ∧
    3*D + 2*L + 2 ≤ Marker.time g ∧
    Marker.time g ≤ Gate.time (Bare.attach g) + 76*(g.players.val+2)*L := by
  intro D L x
  have a : D+1 ≤ Gate.time (Bare.attach g) := (gate g).2
  have b : 2*D ≤ Writer.ticks (Bare.table g) := Writer.read_bound _
  have c := relative g _ (Minimum.renamed_minimum g).1
  refine ⟨(Marker.physical g).2,?_,?_⟩
  · rw [split,tailTicks,Marker.ticks]
    unfold L D at *
    omega
  · rw [split]
    exact Nat.add_le_add_left c _

end ATL.Encoding.Listed.Forward.Common.Savings
