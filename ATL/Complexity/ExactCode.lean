import ATL.Complexity.GeneralComplete
import ATL.Complexity.TightHard

/-! A single ordered list of players projects all strategic fields.
The disjunction of membership bits is computed over the whole stream. -/
namespace ATL.Complexity.ExactCode
open Encoding Instructions OpPositions
variable {k p : Nat}

def pick (xs : List (Fin k)) (v : Vector Bool k) : Vector Bool xs.length :=
  Vector.ofFn fun j => v[(xs.get j).val]

theorem cells (xs : List (Fin k)) (v : Vector Bool k) :
    (pick xs v).toList = xs.map (fun a => v[a.val]) := by
  apply List.ext_getElem <;> simp [pick]

def project (xs : List (Fin k)) : Op k p → Op xs.length p
  | .atom a => .atom a
  | .neg => .neg
  | .disj => .disj
  | .next c => .next (pick xs c)
  | .always c => .always (pick xs c)
  | .until c => .until (pick xs c)

theorem degree (xs : List (Fin k)) (o : Op k p) : arity (project xs o) = arity o := by
  cases o <;> rfl

theorem tree (xs : List (Fin k)) (f : InputFormula k p) :
    (code f).map (project xs) = code (f.selectPlayers xs) := by
  induction f <;> simp only [code,InputFormula.selectPlayers,List.map_cons,List.map_append,
    List.map_nil,project, *] <;> rfl

def uses (i : Fin k) : Op k p → Bool
  | .next v | .always v | .until v => v[i.val]
  | _ => false

theorem support (f : InputFormula k p) (i : Fin k) :
    (code f).any (uses i) = f.mentions i := by
  induction f <;> simp [code,uses,InputFormula.mentions, *,Bool.or_assoc]

end ATL.Complexity.ExactCode
