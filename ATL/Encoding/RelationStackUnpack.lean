import ATL.Encoding.RelationStackUnpackCodes

/-! Run the same reader on each board. Swap the complete banks,
keeping the reversed coalition mask in its own lane. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type}

def twin (a b : Stack.Bank Word) (m : Word) : Data PairLane :=
  joinData (joinData (joinData (pack a) (five m [] [] [] [])) emptyData)
    (joinData (pack b) emptyData)

def exchangeGames : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => some (.inr (.inl i))
  | .inr (.inl i) => some (.inl (.inl (.inl i)))
  | j => some j

theorem exchange_banks (a b : Stack.Bank Word) (m : Word) :
    apply exchangeGames (twin a b m) = twin b a m :=
  pair_ext (sweep_ext rfl rfl) rfl (sweep_ext rfl rfl)

def toSeed : Plan PairLane := route fun
  | .inl (.inl (.inl i)) => match i.val with
    | 1 => some (.inr (.inl 7))
    | 2 => some (.inl (.inl (.inl 7)))
    | 5 => some (.inr (.inl 11))
    | 6 => some (.inl (.inl (.inl 11)))
    | 13 => some (.inr (.inl 6))
    | _ => none
  | .inl (.inl (.inr j)) => five (some (.inr (.inl 4))) (some (.inr (.inl 13)))
      (some (.inl (.inl (.inl 4)))) (some (.inl (.inl (.inl 13))))
      (some (.inl (.inl (.inr 0)))) j
  | .inl (.inr j) => match j.val with
    | 0 => some (.inr (.inl 3))
    | 1 => some (.inl (.inl (.inl 3)))
    | _ => none
  | .inr (.inl _) => none
  | .inr (.inr j) => five (some (.inr (.inl 8))) (some (.inl (.inl (.inl 8))))
      (some (.inr (.inl 5))) none none j

def decodedGame (x : Bare.Game) := (Unpack.ready x .done).data
def packedGame (x : Bare.Game) := (Unpack.launch (Bare.bits x).reverse []).data

theorem to_seed (z : Instance) :
    apply toSeed (twin (decodedGame (rightBare z)) (decodedGame (leftBare z))
      z.mask.toList.reverse) = seedData z := by
  apply pair_ext
  · exact sweep_ext rfl rfl
  · funext j
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases e with rfl|rfl|rfl <;> rfl
  · exact sweep_ext rfl rfl

def readGame (next : R) :=
  extendStage (J := SweepLane) (extendStage (J := Fin 3)
    (routed Unpack.prog .input next (keepAll (I := SweepLane))))

theorem read_game (next : R) (x : Bare.Game) (b : Stack.Bank Word) (m : Word) :
    Transfer (readGame next) (readGame next).start (twin (packedGame x) b m)
      (Unpack.time x+2) next (twin (decodedGame x) b m) := by
  have g := routed_local Unpack.prog next (keepAll (I := SweepLane)) (five m [] [] [] [])
    (Unpack.first x)
  rw [keep_eq] at g
  exact extended_transfer (extended_transfer g emptyData) (joinData (pack b) emptyData)

def unpackStage (next : R) :=
  let D := sendTo next toSeed
  let C := splice (readGame D.start) D
  let B := splice (sendTo C.start exchangeGames) C
  splice (readGame B.start) B

def unpackStageCode : FiniteCode (stageType (unpackStage ())) :=
  let a := unpackCode.sum Numbering.unit
  ⟨_,a.sum (Numbering.unit.sum (a.sum Numbering.unit))⟩

variable (z : Instance)

def unpackData := twin (packedGame (leftBare z)) (packedGame (rightBare z)) z.mask.toList.reverse
def unpackSteps := Unpack.time (leftBare z)+2+(1+(Unpack.time (rightBare z)+2+1))

theorem unpack_run (next : R) :
    Transfer (unpackStage next) (unpackStage next).start (unpackData z) (unpackSteps z)
      next (seedData z) := by
  let D := sendTo next toSeed
  let C := splice (readGame D.start) D
  let B := splice (sendTo C.start exchangeGames) C
  let x := leftBare z
  let y := rightBare z
  let m := z.mask.toList.reverse
  have a := read_game B.start x (packedGame y) m
  have b := sent C.start exchangeGames (twin (decodedGame x) (packedGame y) m)
  rw [exchange_banks] at b
  have c := read_game D.start y (decodedGame x) m
  have d := sent next toSeed (twin (decodedGame (rightBare z)) (decodedGame (leftBare z))
    z.mask.toList.reverse)
  rw [to_seed] at d
  exact splice_run _ _ a (splice_run _ _ b (splice_run _ _ c d))

end ATL.Encoding.Listed.Relation.StackSweep
