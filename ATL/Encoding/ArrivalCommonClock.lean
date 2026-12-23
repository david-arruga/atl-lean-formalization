import ATL.Encoding.ArrivalCommonHalt
import ATL.Encoding.ArrivalCommonBudget

/-! Charge both widths on the source scale. Applying a polynomial to the
entire intermediate ordinary word would lose the desired degree. Only the
linear part of the second machine uses that length. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer

theorem setup_le (k p u q B : Nat) (hk : k ≤ B) (hp : p ≤ B)
    (hu : u ≤ B) (hq : q ≤ B) (pu : 0 < u) (pq : 0 < q) :
    setup k p u q ≤ 6*B^2 + 22*B + 22 := by
  have wu : indexWidth u ≤ B := by
    have := Nat.log2_le_self (u-1)
    unfold indexWidth; omega
  have wq : indexWidth q ≤ B := by
    have := Nat.log2_le_self (q-1)
    unfold indexWidth; omega
  have a := Prime.width_le u B hu
  have b := Prime.width_le q B hq
  have c := Nat.mul_le_mul hu (show 1+(indexWidth q+1)+(indexWidth q+1) ≤ 2*B+3 by omega)
  rw [Nat.mul_add B,Nat.mul_left_comm B 2,← Nat.pow_two,Nat.mul_comm B 3] at c
  unfold setup headCost refCost
  omega

theorem table_le (d : Bare.Table) :
    cost d ≤ setup d.players.val d.atoms.val d.states.val d.keys.val +
      12*(Bare.encode d).length + 18*d.keys.val + 1 := by
  have a := many_le (RowPass.tableRows d)
  have b := output_le (RowPass.tableRows d)
  have n : (RowPass.tableRows d).length = d.keys.val := by simp [RowPass.tableRows]
  rw [cost,input,output,List.length_append,List.length_append]
  omega

theorem intermediate (x : GameInput) :
    let B := Measure.units x
    (Bare.result x).length ≤ B^3+5*B^2+3*B+4 := by
  have a := Measure.transfer x
  have b := Measure.cancel x
  rw [← Bare.output,List.length_append,putTree_length,List.length_nil] at b
  dsimp only at *
  omega

theorem cubic (g : Bare.Game) :
    ticks (Bare.table g) ≤ 480 * (Measure.units (Bare.attach g))^3 := by
  let x := Bare.attach g
  let B := Measure.units x
  let d := Bare.table g
  have k : d.players.val ≤ B := by
    change x.players.val ≤ Measure.units x
    unfold Measure.units; omega
  have p : d.atoms.val ≤ B := by
    change x.atoms.val ≤ Measure.units x
    unfold Measure.units; omega
  have u : d.states.val ≤ B := by
    change (Forward.output x).states.val ≤ Measure.units x
    rw [Forward.states]; unfold Measure.units; omega
  have q : d.keys.val ≤ B := (Measure.scale x).2.1
  have a := setup_le _ _ _ _ B k p u q d.states.property d.keys.property
  have b := table_le d
  have c : (Bare.encode d).length ≤ B^3+5*B^2+3*B+4 := by
    have h := intermediate x
    rw [Bare.encoded] at h
    exact h
  have pos : 0 < B := Nat.lt_of_lt_of_le d.keys.property q
  have sq : B ≤ B^2 := (Measure.scale x).2.2.2.2.1
  have cube : B^2 ≤ B^3 := (Measure.scale x).2.2.2.2.2
  change 2*(cost d+1) ≤ 480*B^3
  omega

end ATL.Encoding.Listed.Forward.Common.Writer
