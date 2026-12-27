import ATL.Complexity.ImplicitCellMembership
import ATL.Complexity.FlatWindows

/-! Boolean structure, strategic depth and coalition payloads on raw suffixes. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def boolTag (w : Word) :=
  tagAt false false false w ∨ tagAt false false true w ∨ tagAt false true false w

def modal := tagAt false true true

def body (k : Nat) (w : Word) := (w.drop 3).drop k

def plain (k p : Nat) (w : Word) := every k p w boolTag

def checked (k p : Nat) (w : Word) :=
  every k p w (fun u => boolTag u ∨ (modal u ∧ plain k p (body k u)))

theorem plain_eq (f : Tree k p) (r : Word) :
    plain k p (putTree f r) ↔ Flat.propOnly f.decode := by
  unfold plain
  rw [every_eq]
  induction f generalizing r <;> simp only [visit, *] <;>
    simp [InputFormula.decode,Flat.propOnly,boolTag,tagAt,putTree]

theorem body_eq (c : Vector Bool k) (f : Tree k p) (r : Word) :
    body k (putTree (.next c f) r) = putTree f r := by
  simp [body,putTree]

theorem prop_next (f : Tree k p) (h : Flat.propOnly f.decode) :
    Flat.nextOnly f.decode := by
  induction f <;> simp [InputFormula.decode,Flat.propOnly,Flat.nextOnly] at * <;> grind

theorem checked_eq (f : Tree k p) (r : Word) :
    checked k p (putTree f r) ↔ Flat.nextOnly f.decode := by
  unfold checked
  rw [every_eq]
  induction f generalizing r <;> simp only [visit,body_eq,plain_eq, *] <;>
    simp [InputFormula.decode,Flat.nextOnly,boolTag,modal,tagAt,putTree]
  exact fun h => prop_next _ h

end ATL.Complexity.FlatSAT
