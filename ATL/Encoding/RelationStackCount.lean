import ATL.Encoding.RelationStackMenus

/-! Materialize the product of the state counts. The script restores
the unary width and writes the product to its output stack. A separate
charged sweep moves it to the counter and retrieves the seed bits. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {R I : Type}

def sendTo (next : R) (a : Plan I) : Stage Unit R I where
  start := ()
  input _ := blank
  answer _ := none
  rule _ _ := (.inr next,a)

theorem sent (next : R) (a : Plan I) (s : Data I) :
    Transfer (sendTo next a) () s 1 next (apply a s) := .exit rfl rfl

def countBank (q r : Nat) (x y o u v : Word) : Data IterLane :=
  joinData (joinData (pack (Framed.ready {} (Stack.unary q) [] r []))
    (five x y o [] [])) (registers 0 u v)

def countedBank (q r : Nat) (x y o u v : Word) : Data IterLane :=
  joinData (joinData (pack (Framed.ready {} [] [] r (Stack.unary (q*r))))
    (five x y o [] [])) (registers 0 u v)

def sendCount : Plan IterLane := route fun
  | .inl (.inl i) => if i.val = 14 then some (.inl (.inr 2)) else some (.inl (.inl i))
  | .inl (.inr j) => if j.val = 2 then none else some (.inl (.inr j))
  | .inr j => if j.val = 0 then some (.inl (.inl 14)) else some (.inr j)

def countStage (next : R) :=
  splice (extendStage (framedStage RepeatCount.build () keepAll)) (sendTo next sendCount)

variable (next : R) (q r : Nat) (x y o u v : Word)

theorem send_count :
    apply sendCount (countedBank q r x y o u v) =
      joinData (turning r o x y [] []) (registers (q*r) u v) := by
  funext k
  cases k with
  | inl i =>
    have e : (fun j => apply sendCount (countedBank q r x y o u v) (.inl j)) =
        turning r o x y [] [] := sweep_ext rfl rfl
    exact congrFun e i
  | inr j =>
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases e with rfl|rfl|rfl <;> rfl

theorem count_transfer :
    Transfer (countStage next) (countStage next).start (countBank q r x y o u v)
      (RepeatCount.ticks q r+3) next
      (joinData (turning r o x y [] []) (registers (q*r) u v)) := by
  have g := RepeatCount.count q r []
  rw [List.append_nil,← RepeatCount.unary] at g
  have h := framed_script g () (keepAll (I := SweepLane)) (five x y o [] [])
  rw [keep_eq] at h
  have f := sent next sendCount (countedBank q r x y o u v)
  rw [send_count] at f
  exact splice_run _ _ (d := RepeatCount.ticks q r+2) (e := 1) (extended_transfer h (registers 0 u v)) f

variable (z : Instance) (back : Bool)

def fromCount (back : Bool) :=
  chain (countStage (fromMenus back).start) (fromMenus back)

def countData := countBank z.left.states.val z.states.val
  (Pipeline.x z).reverse (Pipeline.y z).reverse (Initial.bits z).reverse
  (putHeader z.left.start.val []) (putHeader z.point.val [])

def countSteps := RepeatCount.ticks z.left.states.val z.states.val+3+menusSteps z back

theorem count_first :
    First (fromCount back) (fromCount back).start (countData z) (countSteps z back)
      (VM.decision z back) :=
  transfer _ _ (count_transfer _ _ _ _ _ _ _ _) (menus_first z back)

theorem count_time :
    2*countSteps z back = Pipeline.remaining back z+
        (z.left.states.val*z.states.val*((6*z.states.val+8)*z.left.states.val+4)+9) := by
  rw [countSteps,Nat.mul_add,menus_time]
  unfold Pipeline.remaining RepeatCount.time
  omega

end ATL.Encoding.Listed.Relation.StackSweep
