import ATL.Encoding.RelationPipelineGenerate

namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Physical Validation

variable (K : Nat) (back : Bool) (z : Instance)

def x := Rows.menus (Initial.left z)
def y := Rows.menus (Initial.right z)
def menusTime := turnTime (x z) (y z)+1+(stagesTime back z+1+loadTime back z)

def menus (z : Instance) : State K back :=
  .menus (Cell.idx z.left.start.val) (Cell.idx z.point.val)
    (place (Stack.unary (z.left.states.val*z.states.val))) (Sweep.width z.states.val)
    (place (Initial.bits z).reverse)
    (turn (place (x z).reverse),turn (place (y z).reverse))

theorem prepare :
    (machine K back).First (menus K back z) (menusTime back z) (finish z) := by
  let f := State.menus (K := K) (back := back) (Cell.idx z.left.start.val) (Cell.idx z.point.val)
    (place (Stack.unary (z.left.states.val*z.states.val))) (Sweep.width z.states.val)
    (place (Initial.bits z).reverse)
  have g := flipped (x z) (y z)
  have e : pairFlip.stopped (Copies.ready (x z),Copies.ready (y z)) = true := g.stop
  apply g.thenRun (machine K back) f (menusLink _ _ _ _ _) (fun _ => rfl)
  simp only [machine,f,tick,e,if_true]
  exact generate K back z

def remaining := RepeatCount.time z.left.states.val z.states.val+1+menusTime back z

theorem point {n : Nat} (i : Fin n) : Numeral.unary [i] = putHeader i.val [] := by
  simp [Numeral.unary]

theorem resume :
    (machine K back).First (forward (Indexed.answer z)) (remaining back z) (finish z) := by
  let f := State.count (K := K) (back := back) (Cell.idx z.left.start.val) (Cell.idx z.point.val)
    (place (x z).reverse) (place (y z).reverse) (place (Initial.bits z).reverse)
  have g := RepeatCount.first z.left.states.val z.states.val
  have t := g.thenRun (machine K back) f (countLink _ _ _ _ _) (fun _ => rfl) (prepare K back z)
  have e : (Initial.ready z).tapes.out = place (Initial.bits z).reverse := by
    simp [Initial.ready,Seed.result,Initial.bits]; rfl
  simp only [Indexed.answer,Indexed.saved,point,Rows.endAt,forward,e]
  exact t

end ATL.Encoding.Listed.Relation.VM.Pipeline
