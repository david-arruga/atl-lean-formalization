import ATL.Complexity.ExactPasses

/-! Removing holes restores ordinary binary fields and selects the
same ordered list of names in every mask. -/
namespace ATL.Complexity.ExactOutput
open Encoding Instructions ExactControl ExactLayout ExactCode ExactPasses OpPositions
variable {k p : Nat}

def takeBit (x : C) := if x == hole then none else some (bit x)
def pack (w : Strip21) := w.filterMap takeBit

theorem cat (x y : Strip21) : pack (x ++ y) = pack x ++ pack y := List.filterMap_append

theorem raw (w : Word) : pack (TapeView.raw 21 w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact congrArg (List.cons _) ih

theorem mask (h v : Fin k → Bool) (xs : List (Fin k)) :
    pack (field h xs [] v) = (xs.filter h).map v := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change pack (save (h i) (v i) :: field h xs [] v) = _
    rw [List.filter_cons]
    cases e : h i <;> cases b : v i <;> simp [b,pack,takeBit,save,
      kept,hole,bit,tag,BitTrack.pack] at ih ⊢ <;> exact ih

theorem one (h : Fin k → Bool) (xs : List (Fin k)) (o : Op k p) :
    pack (token (field h xs []) o) = put (project (xs.filter h) o) [] := by
  cases o with
  | atom a =>
    exact congrArg (fun z => false :: false :: false :: z) (raw (putIndex a []))
  | neg | disj => rfl
  | next v | always v | «until» v =>
    simp only [project,put,List.append_nil,cells]
    rw [← show _ = (xs.filter h).map (fun i => v[i.val]) from mask h (values v) xs]
    rfl

theorem stream (h : Fin k → Bool) (xs : List (Fin k)) (os : List (Op k p)) :
    pack (os.flatMap (token (field h xs []))) = bits (os.map (project (xs.filter h))) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.flatMap_cons,cat,one,ih]
    exact (OpPositions.append ..).symm

theorem header (h : Fin k → Bool) (xs : List (Fin k)) (w : Word) :
    pack (field h xs [] (fun _ => true)) ++ false :: w = putHeader (xs.filter h).length w := by
  rw [mask]
  generalize xs.filter h = ys
  induction ys with
  | nil => rfl
  | cons i ys ih => rw [List.length_cons,putHeader,← ih]; rfl

def finalRow (x : FormulaInput) := stage x.tree (List.finRange x.players) []

theorem output (x : FormulaInput) : pack (finalRow x) = encodeFormula x.tight := by
  rw [finalRow,stage,line,cat]
  change _ ++ false :: pack (rest _ _) = _
  rw [rest,cat,raw,stream,tree,header,← putHeader_append,List.nil_append]
  unfold OpPositions.bits
  rw [same_bits]
  rfl

end ATL.Complexity.ExactOutput
