import ATL.Encoding.StackBounds
import ATL.Encoding.GameCost

/-! A validated path from the original word to the stack evaluator.
Only the table is materialized by the second pass. Its unused formula
field is a constant atom, and load reads the actual payload directly. -/
namespace ATL.Encoding.WordEval
open Block Instructions RegionPass RegionEval RegionStack

def frame (w : Word) : Option (GameInput × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rows,e) ← ((rowBlock k.val p.val q.val).seq q.val).read d
  some (⟨k,p,q,s,rows,.atom ⟨0,p.property⟩⟩,e)

abbrev table (x : GameInput) : GameInput := {x with formula := .atom ⟨0,x.atoms.property⟩}

theorem frame_encode (x : GameInput) :
    frame (encodeGame x) = some (table x,putTree x.formula []) := by
  simp [frame,encodeGame,roundTrip,table]

theorem same_safety (x : GameInput) (c : Vector Bool x.players.val)
    (r : Report x.states.val) (i : Nat) : safety (table x) c r i = safety x c r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [safety,ih]
    rfl

theorem same_reach (x : GameInput) (c : Vector Bool x.players.val)
    (r t : Report x.states.val) (i : Nat) : reach (table x) c r t i = reach x c r t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [reach,ih]
    rfl

theorem same_step (x : GameInput) (op : Op x.players.val x.atoms.val)
    (st : List (Report x.states.val)) : step (table x) op st = step x op st := by
  cases op <;> cases st with
  | nil => rfl
  | cons r rs => cases rs <;> simp only [step,same_safety x,same_reach x] <;> rfl

theorem same_run (x : GameInput) (ops : List (Op x.players.val x.atoms.val))
    (st : List (Report x.states.val)) : run (table x) ops st = run x ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    simp only [run,same_step x op st]
    cases step x op st with
    | none => rfl
    | some u => exact ih u

structure Result where
  value : Bool
  instructions : Nat
  sweeps : Nat
  probes : Nat
  deriving Repr, DecidableEq

def body (w : Word) : Option Result := do
  let (x,payload) ← frame w
  let ops ← load x.players.val x.atoms.val payload
  let [r] ← run x ops [] | none
  some ⟨atS r x.start,ops.length,r.sweeps,r.probes⟩

def summary (x : GameInput) : Result :=
  ⟨x.check,x.formula.decode.nodeCount,rounds x.states.val x.formula,
    (eval x x.formula).probes⟩

theorem body_encode (x : GameInput) : body (encodeGame x) = some (summary x) := by
  unfold body
  rw [frame_encode]
  change (load x.players.val x.atoms.val (putTree x.formula [])).bind _ = _
  rw [load_tree]
  change (run (table x) (code x.formula).reverse []).bind _ = _
  rw [same_run x (code x.formula).reverse [],compiled]
  simp [summary,table,same,code_length,(accounting x x.formula).2]

def measure (w : Word) : Nat × Option Result :=
  let check := GameCost.scan w
  (check.2,if GameCost.answer check then body w else none)

theorem measured (w : Word) :
    (measure w).2 = (decodeGame w).map summary := by
  simp only [measure,(GameCost.validation w).1]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    change body w = some (summary x)
    rw [(decodeGame_iff ..).mp h,body_encode]

def decideWord (w : Word) := (measure w).2.any Result.value

theorem correct (w : Word) : decideWord w = modelCheck w := by
  rw [decideWord,measured,modelCheck]
  cases decodeGame w <;> rfl

end ATL.Encoding.WordEval
