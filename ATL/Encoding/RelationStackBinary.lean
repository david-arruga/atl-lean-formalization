import ATL.Encoding.RelationStackFour

/-! Enter from the two prepared sides and the finished seed writer.
All four numeral streams are converted sequentially. The saved menu
and label data are not reconstructed from a decoded game. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type}

def binaryStage (target : R) :=
  splice (fourStage ()) (sendTo target toNumbers)

def binaryCode : FiniteCode (stageType (binaryStage ())) :=
  sumCode fourCode ⟨_,Numbering.unit⟩

variable (z : Instance)

def leftBare := Consumer.image (Relation.source (lhs z))
def rightBare := Consumer.image (Relation.source (rhs z))

def savedMenus := keepMenus (savedSeed z) (menuStream (lhs z)) (menuStream (rhs z))
  (Stack.unary z.left.players.val)

def binaryData :=
  fieldBank (five (Unpack.point (leftBare z)) (Streams.destinations (leftBare z))
    (Unpack.point (rightBare z)) (Streams.destinations (rightBare z)) z.mask.toList.reverse)
    (fieldWidths z.left.states.val z.states.val) (savedMenus z)

def binarySteps := fourSteps [(leftBare z).start] (Numeral.tape (leftBare z))
  [(rightBare z).start] (Numeral.tape (rightBare z)) + 1

theorem single_point (x : Bare.Game) : Unpack.point x = Numeral.binary [x.start] := by
  simp [Unpack.point,Numeral.binary]

theorem binary_run (next : R) :
    Transfer (binaryStage next) (binaryStage next).start (binaryData z) (binarySteps z) next
      (numbersData z) := by
  have g := four_run () [(leftBare z).start] (Numeral.tape (leftBare z))
    [(rightBare z).start] (Numeral.tape (rightBare z)) z.mask.toList.reverse (savedMenus z)
  let a := unaryFields [(leftBare z).start] (Numeral.tape (leftBare z))
    [(rightBare z).start] (Numeral.tape (rightBare z)) z.mask.toList.reverse
  have f := sent next toNumbers
    (fieldBank a (fieldWidths z.left.states.val z.states.val) (savedMenus z))
  unfold a savedMenus at f
  erw [fields_route] at f
  unfold binaryData
  rw [single_point,single_point,Numeral.order,Numeral.order]
  exact splice_run _ _ g f

open Physical

def physicalNumbers (K : Nat) (s : Data PairLane) : Numbers.State K :=
  let a := fun i => place (s (.inl (.inl (.inr i))))
  let w := fun i => place (s (.inl (.inr i)))
  let b := fun i => place (s (.inr (.inr i)))
  let seed : Local.State Seed.PC := ⟨.done,unpack fun i => s (.inr (.inl i))⟩
  .convert ⟨b 0,b 1,b 2,a 4,Local.install seed⟩
    (Numeral.input (a 0) (w 0),Numeral.input (a 1) (w 0))
    (Numeral.input (a 2) (w 1),Numeral.input (a 3) (w 1))

theorem binary_forward (K : Nat) :
    physicalNumbers K (binaryData z) = Numbers.forward (Initial.answer z) := rfl

def binaryBudget (K n : Nat) := 4*Numeral.budget (work K n)+13

theorem binary_bound (K : Nat) (cap : z.left.players.val ≤ K) (ok : legal z) :
    binarySteps z ≤ binaryBudget K (pair.bits z).length := by
  obtain ⟨a,b⟩ := costs z K cap
  obtain ⟨l,x⟩ := Numeral.gameBound (leftBare z) (work K (pair.bits z).length) (Nat.le_trans (Unpack.emitted _ ok.1) (by omega))
  obtain ⟨r,y⟩ := Numeral.gameBound (rightBare z) (work K (pair.bits z).length) (Nat.le_trans (Unpack.emitted _ ok.2) (by omega))
  unfold binarySteps binaryBudget fourSteps streamSteps
  omega

theorem binary_poly (K : Nat) : Pipeline.Polynomial (binaryBudget K) := by
  unfold binaryBudget
  simp only [Numeral.budget,work]
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul | apply Pipeline.Polynomial.power

def binarySuffix (K : Nat) (back : Bool) : Suffix PairLane K back :=
  let T := numbersSuffix K back
  prepend T (binaryStage T.device.start) binaryCode binaryData (binaryBudget K)
    (binary_poly K) (fun w cap ok => ⟨_,binary_bound w K cap ok,binary_run w _⟩)

theorem binary_first (K : Nat) (back : Bool) :
    let T := binarySuffix K back
    First T.device T.device.start (binaryData z)
      (binarySteps z+(groupingSteps z+indexSteps z back)) (VM.decision z back) :=
  transfer _ _ (binary_run z _) (numbers_first z K back)

end ATL.Encoding.Listed.Relation.StackSweep
