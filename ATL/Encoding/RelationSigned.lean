import ATL.Model.SignedMatrix
import ATL.Encoding.RelationLanguage

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (Y : Board k p r) (m n : Fin k.val → Bool)

def signed (d : Nat) :=
  Signed.rounds (table X m) (table Y m) (table X n) (table Y n) d

def mixed : Option Bool :=
  if accepted X && accepted Y then some (get (signed X Y m n (q*r)) X.start Y.start)
  else none

theorem equal_masks : mixed X Y m m = solve X Y m true := by
  simp only [mixed,signed,Signed.same,solve,answer]

theorem signed_correct (x : Valid X) (y : Valid Y) :
    mixed X Y m n = some true ↔
      ((source X).system x).toModel.NextInclusion ((source Y).system y).toModel
        (· = side m) (· = side n) X.start Y.start := by
  simp only [mixed,(accepted_iff _).mpr x,(accepted_iff _).mpr y,Bool.and_self,if_true,
    Option.some.injEq]
  exact Signed.decides _ _ _ _ _ _ _ _ (represents X m x) (represents Y m y)
    (represents X n x) (represents Y n y) _ _

theorem complement (x : Valid X) (y : Valid Y) :
    mixed X Y m (fun a => !(m a)) = some true ↔
      ((source X).system x).toModel.NextInclusion ((source Y).system y).toModel
        (· = side m) (· = (fun a => ¬ side m a)) X.start Y.start := by
  rw [signed_correct _ _ _ _ x y]
  have e : side (fun a => !(m a)) = (fun a => ¬ side m a) := by
    funext a
    simp [side]
  rw [e]

def compare (w : Word) : Option Bool :=
  (decode w).bind fun z => mixed (lhs z) (rhs z) (selected z) (fun a => !(selected z a))

theorem compare_invalid (w : Word) :
    compare w = none ↔ ¬ ∃ z, w = pair.bits z ∧ legal z := by
  simp only [← decoded,compare]
  cases decode w with
  | none => simp
  | some z => simp [mixed,accepted_iff,legal]

theorem compare_true (z : Instance) (ok : legal z) :
    compare (pair.bits z) = some true ↔
      ((source (lhs z)).system ok.1).toModel.NextInclusion
        ((source (rhs z)).system ok.2).toModel (· = side (selected z))
        (· = (fun a => ¬ side (selected z) a)) z.left.start z.point := by
  rw [compare,(decoded _ z).mpr rfl]
  exact complement _ _ _ ok.1 ok.2

end ATL.Encoding.Listed.Relation
