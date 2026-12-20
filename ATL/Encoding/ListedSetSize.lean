import ATL.Encoding.ListedRadixCharge
import ATL.Encoding.ListedSetBisimulation

namespace ATL.Encoding.Listed.Sets
open Wire

/-- Count each state once per distinct move, separately at each state and player. -/
def cardinalities (x : Source) := x.total fun s =>
  ((List.finRange x.players.val).map fun a => mass (moves ((x.rows s).moves a))).sum

def size (x : Source) := x.states.val + cardinalities x

theorem normalized_count (x : Source) :
    (normalize x).memberships = cardinalities x := rfl

theorem count_le (x : Source) : cardinalities x ≤ x.memberships := by
  apply GameBounds.sum_mono
  intro s
  apply GameBounds.sum_mono
  exact fun a => mass_le _

theorem count_eq (x : Source) (h : Reduced x) : cardinalities x = x.memberships := by
  simp only [cardinalities,Source.memberships,Source.total,Row.weight,
    mass_eq _ (h _ _)]

theorem stable (x : Source) : size (normalize x) = size x := by
  rw [size,count_eq _ (reduced x),normalized_count]
  rfl

/-- The non-label model portion includes both unary arity headers. -/
def modelBits (x : Source) :=
  x.states.val + x.players.val + 2 + x.states.val*x.players.val +
    2*x.menuEntries + x.memberships*(1+indexWidth x.states.val)

def labels (x : Source) := x.atoms.val + 1 + x.states.val*x.atoms.val

def query (x : Source) :=
  indexWidth x.states.val + x.formula.payloadBits (indexWidth x.atoms.val)

theorem split_length (x : Source) :
    (encode x).length = modelBits x + labels x + query x := by
  rw [Wire.length,Nat.mul_add x.states.val]
  unfold modelBits labels query Source.framing
  omega

theorem lower (x : Source) : size x ≤ modelBits x := by
  have := count_le x
  unfold size modelBits
  rw [Nat.mul_add x.memberships,Nat.mul_one]
  omega

theorem estimate (x : Source) (ok : x.Valid) :
    modelBits x ≤ x.states.val + 2 + x.memberships*(5+indexWidth x.states.val) := by
  have a : x.states.val*x.players.val ≤ x.menuEntries := Pull.Radix.pairs_le_choices x
  have b := x.menu_bound ok
  have c := x.players_le ok
  unfold modelBits
  rw [Nat.mul_add x.memberships,Nat.mul_add x.memberships]
  omega

theorem upper (x : Source) (ok : x.Valid) (h : Reduced x) :
    modelBits x ≤ size x * (5+indexWidth x.states.val) := by
  apply Nat.le_trans (estimate x ok)
  rw [size,count_eq x h,Nat.add_mul,Nat.mul_add x.states.val]
  have := x.states.property
  omega

theorem normalized_bounds (x : Source) (ok : x.Valid) :
    size x ≤ modelBits (normalize x) ∧
    modelBits (normalize x) ≤ size x * (5+indexWidth x.states.val) := by
  rw [← stable x]
  exact ⟨lower _,upper _ ((validity x).mpr ok) (reduced x)⟩

end ATL.Encoding.Listed.Sets
