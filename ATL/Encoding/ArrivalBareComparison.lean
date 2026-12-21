import ATL.Encoding.ArrivalBareGame

/-! The primary model comparison. A default atom is used only to reuse
the semantic library. Neither codec nor the physical input carries it. -/
namespace ATL.Encoding.Listed.Forward.Bare
def attach (g : Game) : GameInput :=
  ⟨g.players,g.atoms,g.states,g.start,g.rows,.atom ⟨0,g.atoms.property⟩⟩

def table (g : Game) := forget (Shared.pack (attach g))

def expand (d : Table) : Source :=
  ⟨d.players,d.atoms,d.states,d.start,fun t => d.dict (d.ref t),.atom ⟨0,d.atoms.property⟩⟩

theorem comparison (g : Game) :
    let x := attach g
    let d := table g
    let a := Gate.source (bits g)
    let t := Gate.time x
    Gate.answer (Gate.run Gate.reader t a) = some true ∧
    (∀ n, n < t → Gate.answer (Gate.run Gate.reader n a) = none) ∧
    (Gate.run Gate.reader t a).back.work.input = Physical.place (encode d) ∧
    read (encode d) = some (d,[]) ∧
    t ≤ 831*(g.players.val+g.atoms.val+g.states.val+x.game.transitionCount)^3 ∧
    ∃ (ok : (expand d).Valid), ∃ R,
      x.game.toModel.AlternatingBisimulation ((expand d).system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R g.start d.start := by
  intro x d a t
  have h := Gate.modelHalt x
  rw [inputBits,encoded] at h
  refine ⟨h.1,h.2.1,h.2.2,(read_iff ..).mpr (List.append_nil _).symm,Gate.cubic x,valid x,?_⟩
  exact (model x).2.2.2.2

theorem fixedSignature (g : Game) (K P : Nat) (k : g.players.val ≤ K) (p : g.atoms.val ≤ P) :
    let x := attach g
    Gate.time x ≤ 831*(K+P+1)^3*(g.states.val+x.game.transitionCount)^3 := by
  intro x
  let M := g.states.val+x.game.transitionCount
  have pos : 0 < M := by unfold M; have := g.states.property; omega
  have h : Measure.units x ≤ (K+P+1)*M := by
    have := Nat.le_mul_of_pos_right (K+P) pos
    change g.players.val+g.atoms.val+g.states.val+x.game.transitionCount ≤ _
    rw [Nat.succ_mul]
    unfold M at *
    omega
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (Gate.cubic x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))

end ATL.Encoding.Listed.Forward.Bare
