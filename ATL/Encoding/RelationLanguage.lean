import ATL.Encoding.RelationWire

namespace ATL.Encoding.Listed.Relation
open RelationCheck


def lhs (z : Instance) : Board z.left.players z.left.atoms z.left.states.val :=
  ⟨z.left.start,z.left.rows⟩

def rhs (z : Instance) : Board z.left.players z.left.atoms z.states.val :=
  ⟨z.point,z.rows⟩

def selected (z : Instance) := fun i : Fin z.left.players.val => z.mask[i.val]

def legal (z : Instance) := Valid (lhs z) ∧ Valid (rhs z)

/-- The target predicate uses the indexed proposal relation, independently
of the matrix evaluator. -/
def Related (z : Instance) (back : Bool) (ok : legal z) : Prop :=
  let P := (source (lhs z)).system ok.1
  let Q := (source (rhs z)).system ok.2
  ∃ R : Fin z.left.states.val → Fin z.states.val → Prop,
    R z.left.start z.point ∧
    (∀ ⦃u v⦄, R u v → ∀ a, P.label u a ↔ Q.label v a) ∧
    P.Matches Q R (side (selected z)) ∧
    (back = true → Q.Matches P (fun v u => R u v) (side (selected z)))

def test (w : Word) (back : Bool) :=
  (decode w).bind fun z => solve (lhs z) (rhs z) (selected z) back

theorem encoded (z : Instance) (back : Bool) :
    test (pair.bits z) back = solve (lhs z) (rhs z) (selected z) back := by
  rw [test,(decoded _ z).mpr rfl]
  rfl

theorem rejection (w : Word) (back : Bool) :
    test w back = none ↔ ¬ ∃ z, w = pair.bits z ∧ legal z := by
  simp only [← decoded,test]
  cases decode w with
  | none => simp
  | some z => simp [rejected,legal]

theorem yes (z : Instance) (back : Bool) (ok : legal z) :
    test (pair.bits z) back = some true ↔ Related z back ok := by
  rw [encoded]
  exact correct _ _ _ _ ok.1 ok.2

theorem no (z : Instance) (back : Bool) (ok : legal z) :
    test (pair.bits z) back = some false ↔ ¬ Related z back ok := by
  rw [← yes z back ok]
  have h : test (pair.bits z) back ≠ none :=
    fun e => (rejection _ _).mp e ⟨z,rfl,ok⟩
  cases e : test (pair.bits z) back with
  | none => contradiction
  | some b => cases b <;> simp

theorem verdict (w : Word) (back b : Bool) :
    test w back = some b ↔
      ∃ z, w = pair.bits z ∧ ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  constructor
  · intro h
    obtain ⟨z,rfl,ok⟩ : ∃ z, w = pair.bits z ∧ legal z := by
      exact Classical.byContradiction fun hn => by rw [(rejection _ back).mpr hn] at h; contradiction
    refine ⟨z,rfl,ok,?_⟩
    rw [← yes z back ok,h,Option.some.injEq]
  · rintro ⟨z,rfl,ok,e⟩
    cases b
    · exact (no z back ok).mpr (fun h => Bool.false_ne_true (e.mpr h))
    · exact (yes z back ok).mpr (e.mp rfl)

end ATL.Encoding.Listed.Relation
