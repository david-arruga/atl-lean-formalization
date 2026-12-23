import ATL.Encoding.RelationStackCount
import ATL.Encoding.RelationPolynomial

/-! The indexing boundary preserves the seed bank and the two
address headers. The two reversed menu streams occupy extra lanes.
Routing into the counter is one explicit operation. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def indexBank (s : Stack.Bank Word) (x y u v : Word) : Data IterLane :=
  joinData (joinData (pack s) (five x y u v [])) (fun _ => [])

def toCount : Plan IterLane := route fun
  | .inl (.inl i) => match i.val with
    | 1 => some (.inl (.inl 5))
    | 3 => some (.inl (.inl 6))
    | _ => none
  | .inl (.inr j) => five (some (.inl (.inr 0))) (some (.inl (.inr 1)))
      (some (.inl (.inl 14))) none none j
  | .inr j => match j.val with
    | 0 => none
    | 1 => some (.inl (.inr 2))
    | _ => some (.inl (.inr 3))

theorem count_route (s : Stack.Bank Word) (x y u v : Word) (q r : Nat)
    (a : s.player = Stack.unary q) (b : s.usedPlayer = Stack.unary r) :
    apply toCount (indexBank s x y u v) = countBank q r x y s.out u v := by
  funext k
  cases k with
  | inl i =>
    have e : (fun j => apply toCount (indexBank s x y u v) (.inl j)) =
        joinData (pack (Framed.ready {} (Stack.unary q) [] r [])) (five x y s.out [] []) := by
      rw [← a]
      apply sweep_ext
      · change {Framed.ready {} s.player [] r [] with width := s.usedPlayer} =
          Framed.ready {} s.player [] r []
        rw [b,RepeatCount.unary]
        rfl
      · rfl
    exact congrFun e i
  | inr j =>
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases e with rfl|rfl|rfl <;> rfl

variable (z : Instance) (back : Bool)

def indexedData := indexBank (Seed.result (Initial.left z) (Initial.right z) []).data
  (Pipeline.x z).reverse (Pipeline.y z).reverse
  (Numeral.unary [z.left.start]) (Numeral.unary [z.point])

theorem to_count : apply toCount (indexedData z) = countData z := by
  unfold indexedData
  rw [count_route _ _ _ _ _ z.left.states.val z.states.val rfl rfl,
    Pipeline.point,Pipeline.point]
  have e : (Seed.result (Initial.left z) (Initial.right z) []).data.out =
      (Initial.bits z).reverse := by simp [Seed.result,Initial.bits]; rfl
  rw [e]
  rfl

def fromIndex (back : Bool) :=
  chain (sendTo (fromCount back).start toCount) (fromCount back)

def indexSteps := 1+countSteps z back

theorem index_first :
    First (fromIndex back) (fromIndex back).start (indexedData z) (indexSteps z back)
      (VM.decision z back) := by
  have g := sent (fromCount back).start toCount (indexedData z)
  rw [to_count] at g
  exact transfer _ _ g (count_first z back)

open Physical

def physicalCount (K : Nat) (back : Bool) (s : Data IterLane) : Pipeline.State K back :=
  .count (place (s (.inr 1))) (place (s (.inr 2))) (place (s (.inl (.inr 0))))
    (place (s (.inl (.inr 1)))) (place (s (.inl (.inr 2))))
    (Cell.launch RepeatCount.build (place (s (.inl (.inl 1)))) (place [])
      (place (s (.inl (.inl 3)))) (place []))

theorem index_forward (K : Nat) :
    physicalCount K back (apply toCount (indexedData z)) =
      Pipeline.forward (Indexed.answer z) := by
  rfl

theorem index_time :
    2*indexSteps z back = Pipeline.remaining back z+
        (z.left.states.val*z.states.val*((6*z.states.val+8)*z.left.states.val+4)+11) := by
  rw [indexSteps,Nat.mul_add,count_time]
  omega

def suffixBudget (K n : Nat) :=
  Pipeline.rest (VM.scale K n)+ (n*n*((6*n+8)*n+4)+11)

theorem index_bound (K : Nat) (cap : z.left.players.val ≤ K) :
    2*indexSteps z back ≤ suffixBudget K (pair.bits z).length := by
  obtain ⟨a,b⟩ := Relation.both z
  rw [index_time]
  exact Nat.add_le_add (Pipeline.bound K back z cap)
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul a.states b.states)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right
        (Nat.mul_le_mul_left 6 b.states) 8) a.states) 4)) 11)

theorem suffix_polynomial (K : Nat) : Pipeline.Polynomial (suffixBudget K) := by
  unfold suffixBudget
  refine .add (Pipeline.remainingPoly K) ?_
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul

end ATL.Encoding.Listed.Relation.StackSweep
