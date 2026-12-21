import ATL.Encoding.RelationNumeralField

namespace ATL.Encoding.Listed.Relation.VM.Numeral
open Forward Stack
variable {q : Nat}

def binary (xs : List (Fin q)) := xs.flatMap fun i => putIndex i []
def unary (xs : List (Fin q)) := xs.flatMap fun i => putHeader i.val []
def subtotal (xs : List (Fin q)) := (xs.map cost).sum
def time (xs : List (Fin q)) := subtotal xs + 1 + (unary xs).length + 1

theorem batch (xs : List (Fin q)) (w o : Word) :
    Local.run prog (subtotal xs) (next q (binary xs ++ w) o) =
      next q w ((unary xs).reverse ++ o) := by
  induction xs generalizing o with
  | nil => rfl
  | cons i xs ih =>
    rw [show subtotal (i::xs) = cost i+subtotal xs by simp [subtotal],Local.add]
    simp only [binary,unary,List.flatMap_cons,List.append_assoc,List.reverse_append] at *
    rw [indexRun,ih]

def ready (xs : List (Fin q)) := st .done [] (indexWidth q) 0 0 0 [] (unary xs)

theorem first (xs : List (Fin q)) :
    Local.run prog (time xs) (next q (binary xs) []) = ready xs ∧
    ∀ n, prog.final (Local.run prog n (next q (binary xs) [])).pc = true ↔ time xs ≤ n := by
  have g : Local.run prog (subtotal xs + 1 + (unary xs).length) (next q (binary xs) []) =
      st .flip [] (indexWidth q) 0 0 0 [] (unary xs) := by
    have a := batch xs [] []
    have b := flip (unary xs).reverse (indexWidth q) []
    simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at a b
    rw [Local.add _ (subtotal xs + 1),Local.add _ (subtotal xs),a]
    exact b
  exact Local.halt prog g rfl rfl rfl

theorem bound (xs : List (Fin q)) :
    time xs ≤ xs.length * (6*q+4*indexWidth q+1) + 2 := by
  induction xs with
  | nil => simp [time,unary,subtotal]
  | cons i xs ih =>
    have g := costBound i
    simp only [time,subtotal,unary,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.length_append] at ih ⊢
    omega

theorem size (xs : List (Fin q)) : (binary xs).length = xs.length * indexWidth q := by
  simp [binary,List.length_flatMap,putIndex_length,List.map_const',List.sum_replicate_nat]

def input (w d : Physical.Tape) : Local.System PC :=
  ⟨.fetch .next,{uniform (Physical.place []) with right := w,width := d}⟩

theorem physical (xs : List (Fin q)) :
    let a := input (Physical.place (binary xs)) (Physical.place (Stack.unary (indexWidth q)))
    Local.after prog (2*time xs) a = Local.install (ready xs) ∧
    ∀ n, Local.stopped prog (Local.after prog n a).phase = true ↔ 2*time xs ≤ n :=
  Local.physical prog (first xs)

end ATL.Encoding.Listed.Relation.VM.Numeral
