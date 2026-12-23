import ATL.Encoding.RelationStackBoth

/-! Enter the comparison from the unary point and destination streams.
A single reversal of the mask suffices because the first board returns
it. Both board passes are charged in full. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable {R : Type}

def toRows : Plan SweepLane := route fun
  | .inl i => match i.val with
    | 0 => some (.inl 1)
    | 1 => some (.inr 0)
    | _ => none
  | .inr j => if j.val = 0 then some (.inr 1) else none

def maskBank (m l d : Word) : Data SweepLane :=
  joinData (pack (Copies.st .send [] m []).data) (five l d [] [] [])

def maskStage (next : R) : Stage (Copies.PC ⊕ Unit) R PairLane :=
  extendStage (extendStage (routed Copies.prog .send next toRows))

theorem reverse_mask (next : R) (s : Stack.Bank Word) (m l d y e u v : Word) :
    Transfer (maskStage next) (maskStage next).start
      (withSaved (maskBank m.reverse l d) s y e u v) (m.length+1+2) next
      (withSaved (rowBank m l d []) s y e u v) := by
  have g := routed_physical Copies.prog next toRows (five l d [] [] []) (Copies.halves m)
  have f : apply toRows (joinData (pack (Copies.st .done m [] m).data) (five l d [] [] [])) =
      rowBank m l d [] := sweep_ext rfl rfl
  rw [f] at g
  exact extended_transfer (extended_transfer g emptyData) _

def grouping (next : R) :=
  splice (maskStage (bothStage next).start) (bothStage next)

def groupingCode : FiniteCode (stageType (grouping ())) :=
  sumCode ⟨_,copyCode.sum Numbering.unit⟩ bothCode

variable (z : Instance)

def savedSeed := (Seed.result (Initial.left z) (Initial.right z) []).data

def numbersData := withSaved
  (maskBank z.mask.toList.reverse (menuStream (lhs z)) (destStream (lhs z))) (savedSeed z)
  (menuStream (rhs z)) (destStream (rhs z)) (Numeral.unary [z.left.start]) (Numeral.unary [z.point])

def groupingSteps :=
  z.mask.toList.length+1+2 + bothSteps (lhs z) (rhs z) (Relation.selected z)

theorem grouping_run (next : R) :
    Transfer (grouping next) (grouping next).start (numbersData z) (groupingSteps z) next
      (joinData (indexedData z) emptyData) := by
  let u := Numeral.unary [z.left.start]
  let v := Numeral.unary [z.point]
  have g := reverse_mask (bothStage next).start (savedSeed z) z.mask.toList
    (menuStream (lhs z)) (destStream (lhs z)) (menuStream (rhs z)) (destStream (rhs z)) u v
  have h := both_run next (savedSeed z) u v (lhs z) (rhs z) (Relation.selected z)
  unfold boardsData at h
  rw [Indexed.mask] at h
  exact splice_run _ _ g h

open Physical

def physicalSplit (K : Nat) (s : Data PairLane) : Indexed.State K :=
  let a := fun i => place (s (.inl (.inl (.inr i))))
  let b := fun i => place (s (.inr (.inr i)))
  let seed : Local.State Seed.PC := ⟨.done,unpack fun i => s (.inr (.inl i))⟩
  .split ⟨b 2,b 3,Local.install seed⟩ (a 0) (b 0) (a 1) (b 1)
    (Local.install (Copies.st .send [] (s (.inl (.inl (.inl 10)))) []))

theorem numbers_forward (K : Nat) :
    physicalSplit K (numbersData z) = Indexed.forward (Numbers.answer z) := by
  rfl

def groupingBudget (K n : Nat) := n+3 + (gameBudget (work K n)+(1+(gameBudget (work K n)+1)))

theorem grouping_bound (K : Nat) (cap : z.left.players.val ≤ K) (ok : legal z) :
    groupingSteps z ≤ groupingBudget K (pair.bits z).length := by
  obtain ⟨a,b⟩ := costs z K cap
  have x := board_bound _ (Relation.selected z) ok.1 _ a
  have y := board_bound _ (Relation.selected z) ok.2 _ b
  have m := (Relation.both z).1.players
  unfold groupingSteps bothSteps groupingBudget
  rw [Vector.length_toList]
  omega

theorem grouping_poly (K : Nat) : Pipeline.Polynomial (groupingBudget K) := by
  unfold groupingBudget
  simp only [gameBudget,Rows.budget,Rows.factor,Rows.price,Rows.rate,Rows.multiplier,work]
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul | apply Pipeline.Polynomial.power

def numbersSuffix (K : Nat) (back : Bool) : Suffix PairLane K back :=
  let T := padded (indexSuffix K back) (fun _ => (emptyData : Data SweepLane))
  prepend T (grouping T.device.start) groupingCode numbersData (groupingBudget K)
    (grouping_poly K) (fun w cap ok => ⟨_,grouping_bound w K cap ok,grouping_run w _⟩)

def pairCode : Numbering PairLane 43 :=
  iterCode.sum ((Numbering.fin 15).sum (Numbering.fin 5))

theorem numbers_first (K : Nat) (back : Bool) :
    let T := numbersSuffix K back
    First T.device T.device.start (numbersData z) (groupingSteps z+indexSteps z back)
      (VM.decision z back) :=
  transfer _ _ (grouping_run z _) (extended_first (index_first z back) emptyData)

end ATL.Encoding.Listed.Relation.StackSweep
