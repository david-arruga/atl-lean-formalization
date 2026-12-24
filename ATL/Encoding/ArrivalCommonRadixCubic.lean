import ATL.Encoding.ArrivalCommonRadixClock

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
variable (x : GameInput) (g : Bare.Game)

theorem referencesLength :
    (Preamble.output x).length + (Front.targets x).length ≤ 11*(B x)^2 := by
  have e := Slices.copied_length x
  rw [Slices.references,List.length_append] at e
  change (Preamble.ids x.states.val).length + (Front.targets x).length = _ at e
  have f : (output x).states.val ≤ B x := by
    have := (Measure.scale x).2.2.2.1
    rw [Compiler.volume] at this
    exact this
  have w : indexWidth (output x).states.val ≤ B x := by
    have := (Measure.widths x).2
    rw [Compiler.volume] at this
    exact this
  have m := Nat.mul_le_mul (show x.states.val+x.game.transitionCount ≤ B x by
    unfold B Measure.units; omega) (Measure.widths x).1
  unfold B at m
  rw [← Nat.pow_two] at m
  have := (Measure.scale x).2.2.2.2.1
  have pos := x.states.property
  rw [Front.identityPrefix]
  simp only [Writer.headers,Writer.hdr,List.length_append,putHeader_length,List.length_nil,
    Field.dest,Block.index,putIndex_length]
  unfold B Measure.units at *
  omega

theorem handoff : Join.handoff g ≤ 11*B (Bare.attach g) := by
  have a := (Measure.widths (Bare.attach g)).1
  have b := (Measure.widths (Bare.attach g)).2
  have c := (Measure.scale (Bare.attach g)).2.2.2.1
  rw [Compiler.volume] at b c
  have pos := g.states.property
  simp only [Join.handoff,B,Measure.units,Bare.attach] at *
  omega

theorem refined :
    2*Compiler.steps g ≤ 3200*U (Bare.attach g) := by
  let y := Bare.attach g
  have a := combined y
  have b := prepare y
  have c := referencesLength y
  have e := handoff g
  have f : y.states.val ≤ B y := (Measure.scale y).2.1
  have pos := (scales y).1
  have h : B y ≤ (B y)^2 := (Measure.scale y).2.2.2.2.1
  have i := (scales y).2.2.1
  simp only [Compiler.steps,Compiler.emit,Compiler.generate,Compiler.assemble]
  unfold y at *
  omega

theorem clock :
    2*Compiler.steps g ≤ 3130*(B (Bare.attach g))^3 := by
  let y := Bare.attach g
  have a := combined y
  have b : Compiler.setup y ≤ 131*(B y)^3 := by
    have h := Measure.setup y
    have l : Compiler.setup y ≤ Engine.setup y := by
      rw [Compiler.setup,Engine.setup,Engine.remaining]
      omega
    obtain ⟨k,_,_,_,t,w⟩ := Measure.scale y
    unfold B
    omega
  have c := referencesLength y
  have e := handoff g
  have f : y.states.val ≤ B y := (Measure.scale y).2.1
  have j := (scales y).2.2.2
  have pos : 0 < B y := (rowFits y y.start).positive
  have h : B y ≤ (B y)^2 := (Measure.scale y).2.2.2.2.1
  have i : (B y)^2 ≤ (B y)^3 := (Measure.scale y).2.2.2.2.2
  simp only [Compiler.steps,Compiler.emit,Compiler.generate,Compiler.assemble]
  unfold y at *
  omega

theorem original : 2*Compiler.steps g ≤ 3130*(N g)^3 :=
  Nat.le_trans (clock g) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit g) 3))

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
