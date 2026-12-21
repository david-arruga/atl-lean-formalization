import ATL.Model.RelationVolume
import ATL.Encoding.ListedCompiler

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}

/-- A pointed ATS with labels and menus but no supplied resolver.
Using common signature parameters prevents comparing different alphabets. -/
structure Board (k p : Block.Positive) (q : Nat) where
  start : Fin q
  rows : Fin q → Row k.val p.val q

variable (X : Board k p q) (Y : Board k p r) (mask : Fin k.val → Bool)

def source : Source :=
  ⟨k,p,⟨q,Nat.zero_lt_of_lt X.start.isLt⟩,X.start,X.rows,.atom ⟨0,p.property⟩⟩

def Valid := (source X).Valid

def accepted := (source X).reports.all Row.Report.ok

theorem accepted_iff : accepted X = true ↔ Valid X := (source X).valid_iff

def table : Table q p.val :=
  prepare (source X).target.game mask
    (fun s a => inferInstanceAs (Decidable ((X.rows s).labels[a.val] = true)))

theorem represents (ok : Valid X) :
    Represents ((source X).system ok).toModel (side mask) (table X mask) :=
  prepared (source X).target.game mask _

def solve (back : Bool) : Option Bool :=
  if accepted X && accepted Y then
    some (answer (table X mask) (table Y mask) back X.start Y.start)
  else none

theorem rejected (back : Bool) :
    solve X Y mask back = none ↔ ¬ (Valid X ∧ Valid Y) := by
  simp [solve,accepted_iff]

theorem returns (back : Bool) (x : Valid X) (y : Valid Y) (b : Bool) :
    solve X Y mask back = some b ↔
      answer (table X mask) (table Y mask) back X.start Y.start = b := by
  simp [solve,accepted_iff,x,y]

theorem correct (back : Bool) (x : Valid X) (y : Valid Y) :
    let P := (source X).system x
    let Q := (source Y).system y
    solve X Y mask back = some true ↔
    ∃ R : Fin q → Fin r → Prop, R X.start Y.start ∧
      (∀ ⦃u v⦄, R u v → ∀ a, P.label u a ↔ Q.label v a) ∧
      P.Matches Q R (side mask) ∧
      (back = true → Q.Matches P (fun v u => R u v) (side mask)) := by
  intro P Q
  rw [returns X Y mask back x y]
  exact (rounds _ _ _ _ _ (represents X mask x) (represents Y mask y) back (q*r) X.start Y.start).trans
    (Model.Refinement.specified P Q _ back _ _)

end ATL.Encoding.Listed.Relation
