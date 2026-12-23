import ATL.Encoding.RelationStackPrepared
import ATL.Encoding.RelationPipelineReady

/-! Simultaneously reverse two streams. A missing head leaves its
accumulator unchanged. The last test routes both results and writes
the two zero headers required at the start of the first round. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {R : Type}

def turning (r : Nat) (o x y a b : Word) : Data SweepLane :=
  joinData (pack (Framed.ready {} [] [] r o)) (five x y a b [])

def pushHead : Option Bool → Stack.Op
  | none => .keep
  | some b => .push b

def turnBoth (u v : Option Bool) : Plan SweepLane
  | .inl i => (some (.inl i),.keep)
  | .inr j => (some (.inr j),five .pop .pop (pushHead u) (pushHead v) .keep j)

def putMenus : Plan SweepLane
  | .inl i => (some (.inl i),if i.val = 1 || i.val = 2 then .push false else .keep)
  | .inr i => (five (some (.inr 2)) (some (.inr 3)) none none none i,.keep)

def menuStage (next : R) : Stage Unit R SweepLane where
  start := ()
  input _ := blank
  answer _ := none
  rule _ v :=
    let x := v (.inr 0)
    let y := v (.inr 1)
    if x.isSome || y.isSome then (.inl (),turnBoth x y) else (.inr next,putMenus)

variable (next : R) (r : Nat) (o : Word)

theorem put_menus (a b : Word) :
    apply putMenus (turning r o [] [] a b) = layout ⟨a,[],0⟩ ⟨b,[],0⟩ r o :=
  sweep_ext rfl rfl

theorem turn_both (x y a b : Word) :
    apply (turnBoth x.head? y.head?) (turning r o x y a b) =
      turning r o x.tail y.tail (Stack.update (pushHead x.head?) a)
        (Stack.update (pushHead y.head?) b) := by
  cases x <;> cases y <;> exact sweep_ext rfl rfl

theorem menu_run (x y a b : Word) :
    Transfer (menuStage next) () (turning r o x y a b) (max x.length y.length + 1)
      next (layout ⟨x.reverse ++ a,[],0⟩ ⟨y.reverse ++ b,[],0⟩ r o) := by
  induction hn : max x.length y.length generalizing x y a b with
  | zero =>
    have ex : x = [] := List.length_eq_zero_iff.mp (by omega)
    have ey : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    rw [show ([] : Word).reverse ++ a = a by rfl,show ([] : Word).reverse ++ b = b by rfl,
      ← put_menus]
    exact .exit rfl rfl
  | succ n ih =>
    have g : max x.tail.length y.tail.length = n := by
      rw [List.length_tail,List.length_tail]
      omega
    refine Transfer.more (q := ()) (a := turnBoth x.head? y.head?) rfl ?_ ?_
    · cases x <;> cases y <;> first | rfl | simp at *
    · rw [turn_both]
      have h := ih x.tail y.tail (Stack.update (pushHead x.head?) a)
        (Stack.update (pushHead y.head?) b) g
      cases x <;> cases y <;> simpa [List.reverse_cons,List.append_assoc,pushHead,Stack.update] using h

variable (z : Instance) (back : Bool)

def fromMenus (back : Bool) :=
  chain (extendStage (menuStage (prepared back).start)) (prepared back)

def menusData :=
  joinData (turning z.states.val (Initial.bits z).reverse (Pipeline.x z).reverse
    (Pipeline.y z).reverse [] []) (headers z (z.left.states.val*z.states.val))

def turnSteps := max (Pipeline.x z).length (Pipeline.y z).length+1
def menusSteps := turnSteps z + preparedSteps z back

theorem menus_transfer :
    Transfer (extendStage (menuStage next)) () (menusData z) (turnSteps z)
      next (preparedData z) := by
  have g := menu_run next z.states.val (Initial.bits z).reverse (Pipeline.x z).reverse
    (Pipeline.y z).reverse [] []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact extended_transfer g _

theorem menus_first :
    First (fromMenus back) (fromMenus back).start (menusData z) (menusSteps z back)
      (VM.decision z back) :=
  transfer _ _ (menus_transfer _ z) (prepared_first z back)

theorem turn_time :
    2*turnSteps z = Pipeline.turnTime (Pipeline.x z) (Pipeline.y z) := by
  unfold turnSteps Pipeline.turnTime
  omega

theorem menus_time :
    2*menusSteps z back = Pipeline.menusTime back z+
        (z.left.states.val*z.states.val*((6*z.states.val+8)*z.left.states.val+4)+6) := by
  rw [menusSteps,Nat.mul_add,turn_time,prepared_time]
  unfold Pipeline.menusTime
  omega

end ATL.Encoding.Listed.Relation.StackSweep
