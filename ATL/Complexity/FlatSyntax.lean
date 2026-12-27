import ATL.Complexity.FlatConcur

/-! Two languages on the common bit alphabet. In the paper variant the wide marker distinguishes U and R and primitive G is excluded. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

def flat (R : Bool) : Tree k p → Prop
  | .atom _ => True
  | .neg f => flat R f
  | .disj f g => flat R f ∧ flat R g
  | .next _ f => Flat.propOnly f.decode
  | .always _ f => R = false ∧ Flat.propOnly f.decode
  | .until _ f g => Flat.propOnly f.decode ∧ Flat.propOnly g.decode

def unaryG := tagAt true false false
def binary := tagAt true false true
def rhs (k p : Nat) (u : Word) := sibling k p (body k u)

def syntaxOK (k p : Nat) (u : Word) :=
  maskTag u → plain k p (body k u) ∧ (unaryG u → R = false) ∧
    (binary u → plain k p (rhs k p u))

theorem nextMem (c : Vector Bool k) (f : Tree k p) (r : Word) :
    member (putTree (.always c f) r) = InputFormula.members c := by
  funext i; exact propext (payload c _ i)

theorem binaryMem (c : Vector Bool k) (f g : Tree k p) (r : Word) :
    member (putTree (.until c f g) r) = InputFormula.members c := by
  funext i; exact propext (payload c _ i)

theorem alwaysBody (c : Vector Bool k) (f : Tree k p) (r : Word) :
    body k (putTree (.always c f) r) = putTree f r := by simp [body,putTree]

theorem untilBody (c : Vector Bool k) (f g : Tree k p) (r : Word) :
    body k (putTree (.until c f g) r) = putTree f (putTree g r) := by simp [body,putTree]

theorem prop_flat (g : Tree k p) (h : Flat.propOnly g.decode) : flat R g := by
  induction g <;> simp [InputFormula.decode,Flat.propOnly,flat] at * <;> grind

theorem flat_iff (g : Tree k p) (r : Word) :
    every k p (putTree g r) (syntaxOK R k p) ↔ flat R g := by
  rw [every_eq]
  induction g generalizing r <;> simp only [visit, *] <;> unfold syntaxOK <;>
    simp only [rhs,body_eq,alwaysBody,untilBody,sibling_eq,plain_eq] <;>
    simp [maskTag,unaryG,binary,tagAt,putTree,flat] <;> grind [prop_flat]

end ATL.Complexity.FlatSAT.Temporal
