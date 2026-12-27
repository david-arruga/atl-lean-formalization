import ATL.Complexity.LiteralTrace

/-! Literal target syntax. The primitive implication token is the
binary Boolean tag. Only one propositional variable is present. -/
namespace ATL.Complexity.LiteralMachine
open Encoding Block.Paper BlockWriter.Primitive
variable {k : Nat}

def arrow : Word := [false,true,false]
def name : Word := [false,false,false,true]

def commands : InputFormula k 1 → Word
  | .atom _ => copy name ++ close
  | .neg f => copy arrow ++ (push true ++ commands f)
  | .disj f g => copy arrow ++ (push false ++ (copy arrow ++ (push true ++ commands f)) ++ commands g)
  | .next c f => copy (BlockWriter.x c.toList) ++ commands f
  | .always c f => copy (BlockWriter.g c.toList) ++ commands f
  | .until c f g => copy (BlockWriter.u c.toList) ++ (push false ++ commands f ++ commands g)

noncomputable def target (f : InputFormula k 1) := putTree (wire (raise f.decode)) []

theorem payload (f : InputFormula k 1) : Renders (commands f) (target f) := by
  have glue (g : InputFormula k 1) (r : Word) :
      putTree (wire (raise g.decode)) r = target g ++ r := by
    simp only [target,← putTree_append,List.nil_append]
  induction f with
  | atom i =>
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact terminal.prepend name
  | neg f ih =>
    have e : target (.neg f) = arrow ++ (target f ++ zeros) := by
      change arrow ++ putTree (wire (raise f.decode)) zeros = _
      rw [glue]
    rw [e]
    exact ih.suffix.prepend arrow
  | disj f g ih jh =>
    have e : target (.disj f g) = arrow ++ ((arrow ++ (target f ++ zeros)) ++ target g) := by
      change arrow ++ (arrow ++ putTree (wire (raise f.decode)) (zeros ++ target g)) = _
      rw [glue]
      simp only [List.append_assoc]
    rw [e]
    exact (((ih.suffix.prepend arrow).pair jh).prepend arrow)
  | next c f ih =>
    have e : target (.next c f) = BlockWriter.x c.toList ++ target f := by
      simp [target,InputFormula.decode,raise,wire,mask_members,putTree,BlockWriter.x]
    rw [e]
    exact ih.prepend _
  | always c f ih =>
    have e : target (.always c f) = BlockWriter.g c.toList ++ target f := by
      simp [target,InputFormula.decode,raise,wire,mask_members,putTree,BlockWriter.g]
    rw [e]
    exact ih.prepend _
  | «until» c f g ih jh =>
    have e : target (.until c f g) = BlockWriter.u c.toList ++ (target f ++ target g) := by
      rw [target,InputFormula.decode,raise,wire,mask_members,putTree,glue]
      simp [BlockWriter.u,target]
    rw [e]
    exact (ih.pair jh).prepend _

def prologue (k : Nat) := putHeader k (putHeader 2 [])

theorem whole (f : InputFormula k 1) :
    Renders (copy (prologue k) ++ commands f) (inputWord (raise f.decode)) := by
  have e : inputWord (raise f.decode) = prologue k ++ target f := by
    simp only [inputWord,encodeFormula,putFormula,prologue,target,← putHeader_append,List.nil_append]
  rw [e]
  exact (payload f).prepend _

end ATL.Complexity.LiteralMachine
