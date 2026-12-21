import ATL.Encoding.ArrivalMeasureScans

/-! Setup depends on the three headers, point and rows. The potentially
long formula below them contributes no steps. -/
namespace ATL.Encoding.Listed.Forward.Measure
theorem preamble (x : GameInput) :
    Preamble.time x ≤ 2*(units x)^2+10*units x+10 := by
  let B := units x
  obtain ⟨_,b,_,a,_⟩ := scale x
  obtain ⟨c,d⟩ := widths x
  have g := Nat.mul_le_mul b (show 2*indexWidth x.states.val+3 ≤ 2*B+3 by unfold B; omega)
  change _ ≤ B*(2*B+3) at g
  rw [Nat.mul_add B,Nat.mul_left_comm B 2,← Nat.pow_two,Nat.mul_comm B 3] at g
  have f := Preamble.final_le _ x.states.property
  have h := Preamble.mono _ _ (Nat.le_of_lt (Ticket.start x))
  unfold Preamble.time Preamble.price Preamble.sendTime
  dsimp only
  unfold B at g
  unfold Prime.total at *
  omega

theorem setup (x : GameInput) :
    let B := units x
    Engine.setup x ≤ 44*B^3+14*B^2+35*B+38 := by
  intro B
  obtain ⟨_,q,_,u,_⟩ := scale x
  have a := Prime.width_le _ _ q
  have b := Prime.width_le _ _ u
  have h : x.states.val < Prime.total x := Ticket.start x
  have c := Prime.address_le _ _ _ h u
  have d := census x
  have e := preamble x
  have f := (widths x).1
  have g : x.players.val+x.atoms.val+x.states.val ≤ units x := by unfold units; omega
  unfold Engine.setup Engine.remaining Pilot.time Pilot.price B
  omega

end ATL.Encoding.Listed.Forward.Measure
