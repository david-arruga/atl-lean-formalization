import ATL.Encoding.GuardedMentions
import ATL.Encoding.GuardedWire
import ATL.Encoding.ArrivalMass

/-! Interpretation tests for LMO08, Definitions 2.2–2.3. Neither the
number of players nor menu lengths occur in the sum of guard sizes.
Separate the behavior of direct expansion from an obstruction for
any translator required to output literal membership lists. -/
namespace ATL.Encoding.Guarded.Boundary
open Compression Listed

def implicitSize (x : Input) :=
  x.states.val + sum fun i => formulaSize (x.rows i).program

/-- A single state with one unconditional rule. The arity and the
player count are independent. -/
def constant (n d : Nat) : Input where
  players := ⟨n+1,Nat.succ_pos _⟩
  atoms := ⟨1,by decide⟩
  states := ⟨1,by decide⟩
  start := 0
  rows _ := ⟨#v[false],fun _ => ⟨d+1,Nat.succ_pos _⟩,⟨[],0⟩⟩

theorem fixed_mass (n d : Nat) : implicitSize (constant n d) = 2 := rfl

theorem expansion (d : Nat) :
    (ToExplicit.materialize ((constant 0 d).rows (constant 0 d).start)).out.length = d+1 := by
  rw [ToExplicit.output_length]
  exact Nat.one_mul _

theorem unbounded_expansion (b : Nat → Nat) :
    ∃ x : Input, ∃ s, b (implicitSize x) < (ToExplicit.materialize (x.rows s)).out.length := by
  refine ⟨constant 0 (b 2),(constant 0 (b 2)).start,?_⟩
  rw [fixed_mass,expansion]
  exact Nat.lt_succ_self _

/-- Even allowing any valid target, one listed membership per agent
already exceeds a prescribed bound on this family. This conclusion
requires variable signatures, unchanged player counts and extensional
output. It concerns neither shared dictionaries nor fixed signatures. -/
theorem literal_ATS (b : Nat → Nat) :
    ∃ x : Input, implicitSize x = 2 ∧
      ∀ y : Source, y.Valid → y.players.val = x.players.val →
        b (implicitSize x) < Sets.size y := by
  refine ⟨constant (b 2) 0,fixed_mass ..,?_⟩
  intro y ok eq
  have t := Forward.signature y ok
  rw [eq] at t
  change y.states.val + (b 2 + 1) ≤ _ at t
  rw [fixed_mass]
  omega

end ATL.Encoding.Guarded.Boundary
