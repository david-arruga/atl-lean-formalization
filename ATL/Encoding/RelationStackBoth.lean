import ATL.Encoding.RelationStackRowCodes

/-! Group the two games sequentially on a shared workspace. The
first pass returns the mask, so the second pass can read it directly.
The saved seed and both point fields are never decoded by the router. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

abbrev PairLane := IterLane ⊕ SweepLane

def emptyData {I : Type} : Data I := fun _ => []

def withSaved (active : Data SweepLane) (s : Stack.Bank Word) (x y u v : Word) : Data PairLane :=
  joinData (joinData active emptyData) (joinData (pack s) (five x y u v []))

def switchSide : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => match i.val with
    | 0 => some (.inl (.inl (.inl 0)))
    | 1 => some (.inr (.inr 0))
    | _ => none
  | .inl (.inl (.inr j)) => if j.val = 0 then some (.inr (.inr 1)) else none
  | .inl (.inr _) => none
  | .inr (.inl i) => some (.inr (.inl i))
  | .inr (.inr j) => five (some (.inl (.inl (.inr 1)))) none
      (some (.inr (.inr 2))) (some (.inr (.inr 3))) none j

def finishPair : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => some (.inr (.inl i))
  | .inl (.inl (.inr j)) => five (some (.inr (.inr 0))) (some (.inl (.inl (.inr 1))))
      (some (.inr (.inr 2))) (some (.inr (.inr 3))) none j
  | _ => none

theorem pair_ext {s t : Data PairLane}
    (a : (fun i => s (.inl (.inl i))) = (fun i => t (.inl (.inl i))))
    (b : (fun i => s (.inl (.inr i))) = (fun i => t (.inl (.inr i))))
    (c : (fun i => s (.inr i)) = (fun i => t (.inr i))) : s = t := by
  funext k
  rcases k with (i|i)|i
  · exact congrFun a i
  · exact congrFun b i
  · exact congrFun c i

variable {R : Type} (next : R) (s : Stack.Bank Word) (m u v : Word)

theorem switch_eq (x y d : Word) :
    apply switchSide (withSaved (rowBank m [] [] x) s y d u v) =
      withSaved (rowBank m y d []) s x [] u v :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

theorem finish_pair (x y : Word) :
    apply finishPair (withSaved (rowBank m [] [] y) s x [] u v) =
      joinData (indexBank s x y u v) emptyData :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

def boardStage (target : R) : Stage (stageType (batchStage ())) R PairLane :=
  extendStage (extendStage (batchStage target))

theorem saved_transfer {a b d} (h : Transfer (batchStage next) (.inl ()) a d next b)
    (x y : Word) :
    Transfer (boardStage next) (boardStage next).start (withSaved a s x y u v) d next
      (withSaved b s x y u v) :=
  extended_transfer (extended_transfer h emptyData) _

def bothStage (target : R) :=
  let D := sendTo target finishPair
  let C := splice (boardStage D.start) D
  let B := splice (sendTo C.start switchSide) C
  splice (boardStage B.start) B

def bothCode : FiniteCode (stageType (bothStage ())) :=
  sumCode batchCode (sumCode ⟨_,Numbering.unit⟩ (sumCode batchCode ⟨_,Numbering.unit⟩))

variable {k p : Block.Positive} {q r : Nat} (X : Board k p q) (Y : Board k p r)
  (mask : Fin k.val → Bool)

def menuStream := Streams.menus (Consumer.image (Relation.source X))
def destStream := Numeral.unary (Numeral.tape (Consumer.image (Relation.source X)))

def boardsData := withSaved (rowBank (Group.mask mask) (menuStream X) (destStream X) [])
  s (menuStream Y) (destStream Y) u v

def bothSteps := groupSteps X mask+(1+(groupSteps Y mask+1))

theorem both_run :
    Transfer (bothStage next) (bothStage next).start (boardsData s u v X Y mask)
      (bothSteps X Y mask) next
      (joinData (indexBank s (Rows.menus (table X mask)).reverse
        (Rows.menus (table Y mask)).reverse u v) emptyData) := by
  let D := sendTo next finishPair
  let C := splice (boardStage D.start) D
  let B := splice (sendTo C.start switchSide) C
  let x := (Rows.menus (table X mask)).reverse
  let y := (Rows.menus (table Y mask)).reverse
  have a := saved_transfer B.start s u v (board_run B.start X mask) (menuStream Y) (destStream Y)
  have b := sent C.start switchSide
    (withSaved (rowBank (Group.mask mask) [] [] x) s (menuStream Y) (destStream Y) u v)
  rw [switch_eq] at b
  have c := saved_transfer D.start s u v (board_run D.start Y mask) x []
  have d := sent next finishPair (withSaved (rowBank (Group.mask mask) [] [] y) s x [] u v)
  rw [finish_pair] at d
  exact splice_run _ _ a (splice_run _ _ b (splice_run _ _ c d))

end ATL.Encoding.Listed.Relation.StackSweep
