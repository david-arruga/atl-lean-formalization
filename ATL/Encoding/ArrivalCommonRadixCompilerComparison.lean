import ATL.Encoding.ArrivalCommonRadixCubic

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
/-- A promised input with an arbitrary suffix. The output is read at the
head towards the left. Restoration and interpretation are mathematical. -/
theorem comparison (g : Bare.Game) (u : Word) :
    let d := compact g
    let y := Bare.expand (restore d)
    let z := install (boot (Bare.bits g ++ u))
    let t := 2*steps g
    (after t z).tapes.core.out = Physical.place (encode d) ∧
    (after t z).work.input = Physical.place u ∧
    (∀ j, halted (after j z).phase = true ↔ t ≤ j) ∧
    t ≤ 3130*(Measure.units (Bare.attach g))^3 ∧
    t ≤ 3130*(Bare.bits g).length^3 ∧
    (encode d).length ≤ 19 * N g * (indexWidth (N g))^2 ∧
    Common.read (encode d ++ u) = some (d,u) ∧
    restore d = Bare.table g ∧
    d.players = g.players ∧ Sets.Reduced y ∧
    ∃ (ok : y.Valid), ∃ R,
      (Bare.attach g).game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start d.start := by
  obtain ⟨o,r⟩ := (tapes g u _ _).mpr ⟨rfl,rfl⟩
  exact ⟨o,r,(physical g u).2,DirectCost.clock g,DirectCost.original g,upper_bits g,
    (Common.read_iff ..).mpr rfl,exact_table g,Common.comparison g⟩

/-- A transfer to state and profile counts needs an explicit signature
allowance. This is still a compact output theorem. -/
theorem charged (g : Bare.Game) (C : Nat)
    (h : g.players.val + g.atoms.val ≤ C*(g.states.val+(Bare.attach g).game.transitionCount)) :
    2*steps g ≤ 3130*(C+1)^3*(g.states.val+(Bare.attach g).game.transitionCount)^3 := by
  rw [Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.le_trans (DirectCost.clock g)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.succ_mul]
  change g.players.val+g.atoms.val+g.states.val+(Bare.attach g).game.transitionCount ≤ _
  omega

theorem fixedSignature (g : Bare.Game) (K P : Nat) (k : g.players.val ≤ K) (p : g.atoms.val ≤ P) :
    2*steps g ≤ 3130*(K+P+1)^3*(g.states.val+(Bare.attach g).game.transitionCount)^3 :=
  charged g (K+P) (Nat.le_trans (Nat.add_le_add k p)
    (Nat.le_mul_of_pos_right _ (Nat.add_pos_left g.states.property _)))

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
