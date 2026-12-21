import ATL.Encoding.ListedProjectExpandCompose

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

namespace Full

def factor (K P : Nat) := 831*(K+P+1)^3+400*(K+P)+1

theorem fixedSignature (g : Bare.Game) (K P : Nat) (hk : g.players.val ≤ K)
    (hp : g.atoms.val ≤ P) :
    duration g ≤ factor K P*(g.states.val+(Bare.attach g).game.transitionCount)^3 := by
  let B := g.states.val+(Bare.attach g).game.transitionCount
  have b : 0 < B := by unfold B; have := g.states.property; omega
  have pos := Nat.pow_pos (n := 3) b
  have t := Bare.fixedSignature g K P hk hp
  have c := cubic g K P hk hp
  unfold duration factor
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 400]
  unfold B at *
  omega

theorem comparison (g : Bare.Game) (K P : Nat) (hk : g.players.val ≤ K)
    (hp : g.atoms.val ≤ P) :
    let x := Bare.attach g
    let y := Bare.expand (Bare.table g)
    let f := prefixOf y
    let a := start (Bare.bits g)
    let t := duration g
    halt (execute t a) = true ∧
    (∀ n, n < t → halt (execute n a) = false) ∧
    (execute t a).back.work.input = Physical.place (frame.bits f).reverse ∧
    (∀ i : Nat, (execute t a).back.work.input.cells ((i : Int)+1) = (frame.bits f)[i]?) ∧
    (frame.run (frame.bits f)).1 = some (f,[]) ∧
    t ≤ factor K P*(g.states.val+x.game.transitionCount)^3 ∧
    Sets.Reduced y ∧
    ∃ (ok : y.Valid), ∃ R,
      x.game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R g.start f.start := by
  intro x y f a t
  obtain ⟨h,l,e⟩ := first g
  refine ⟨h,l,e,?_,(frame.exactRead ..).mpr (List.append_nil _).symm,
    fixedSignature g K P hk hp,Forward.reduced x,(Bare.comparison g).2.2.2.2.2⟩
  intro i
  unfold a t
  rw [e]
  exact Model.outputCell _ _

end Full

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
