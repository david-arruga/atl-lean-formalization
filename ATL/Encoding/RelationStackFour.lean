import ATL.Encoding.RelationStackField

/-! Two address streams and two destination streams share a single
converter. The finite control chooses the width associated with each
side. The reversed mask, seed and both menu streams are preserved. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type} {q r : Nat}

def fieldWidths (q r : Nat) : Data (Fin 3) := fun j =>
  match j.val with
  | 0 => Stack.unary (indexWidth q)
  | 1 => Stack.unary (indexWidth r)
  | _ => []

def fourStage (next : R) :=
  let D := fieldStage 3 1 next
  let C := splice (fieldStage 2 1 D.start) D
  let B := splice (fieldStage 1 0 C.start) C
  splice (fieldStage 0 0 B.start) B

def fourCode : FiniteCode (stageType (fourStage ())) :=
  sumCode fieldCode (sumCode fieldCode (sumCode fieldCode fieldCode))

theorem five_ext {s t : Data Extra} (a : s 0 = t 0) (b : s 1 = t 1) (c : s 2 = t 2)
    (d : s 3 = t 3) (e : s 4 = t 4) : s = t := by
  funext i
  have g : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
  rcases g with rfl|rfl|rfl|rfl|rfl <;> assumption

variable (next : R) (u x : List (Fin q)) (v y : List (Fin r))
  (m : Word) (t : Data SweepLane)

def binFields := five (Numeral.binary u) (Numeral.binary x) (Numeral.binary v) (Numeral.binary y) m
def unaryFields := five (Numeral.unary u) (Numeral.unary x) (Numeral.unary v) (Numeral.unary y) m

def streamSteps {n : Nat} (xs : List (Fin n)) := 1+(Numeral.time xs+2)
def fourSteps := streamSteps u+(streamSteps x+(streamSteps v+streamSteps y))

theorem four_run :
    Transfer (fourStage next) (fourStage next).start
      (fieldBank (binFields u x v y m) (fieldWidths q r) t) (fourSteps u x v y) next
      (fieldBank (unaryFields u x v y m) (fieldWidths q r) t) := by
  let D := fieldStage 3 1 next
  let C := splice (fieldStage 2 1 D.start) D
  let B := splice (fieldStage 1 0 C.start) C
  let w := fieldWidths q r
  let s := binFields u x v y m
  let a := replaceField s 0 (Numeral.unary u)
  let b := replaceField a 1 (Numeral.unary x)
  let c := replaceField b 2 (Numeral.unary v)
  have f := field_run B.start s w t 0 0 u rfl rfl
  have g := field_run C.start a w t 1 0 x rfl rfl
  have h := field_run D.start b w t 2 1 v rfl rfl
  have i := field_run next c w t 3 1 y rfl rfl
  have e : replaceField c 3 (Numeral.unary y) = unaryFields u x v y m :=
    five_ext rfl rfl rfl rfl rfl
  rw [e] at i
  exact splice_run _ _ f (splice_run _ _ g (splice_run _ _ h i))

def toNumbers : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => if i.val = 10 then some (.inl (.inl (.inr 4))) else none
  | .inl (.inl (.inr j)) => five (some (.inr (.inr 0))) (some (.inl (.inl (.inr 1))))
      none none none j
  | .inl (.inr _) => none
  | .inr (.inl i) => some (.inr (.inl i))
  | .inr (.inr j) => five (some (.inr (.inr 1))) (some (.inl (.inl (.inr 3))))
      (some (.inl (.inl (.inr 0)))) (some (.inl (.inl (.inr 2)))) none j

def keepMenus (s : Stack.Bank Word) (l h agents : Word) :=
  joinData (pack s) (five l h agents [] [])

theorem fields_route (s : Stack.Bank Word) (l h agents : Word) :
    apply toNumbers (fieldBank (unaryFields u x v y m) (fieldWidths q r) (keepMenus s l h agents)) =
      withSaved (maskBank m l (Numeral.unary x)) s h (Numeral.unary y)
        (Numeral.unary u) (Numeral.unary v) :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

end ATL.Encoding.Listed.Relation.StackSweep
