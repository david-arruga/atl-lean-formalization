import ATL.Encoding.RelationStackColumns

/-! Transform a bank of binary stacks in one round trip. The outward
control remembers the previous column for pushes. The inward control
holds the next column for pops. The extra column handles full stacks. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity DoubleSweep
variable {I Q : Type}

structure Controller (Q I : Type) where
  start : Q
  answer : Q → Option Bool
  input : Bool → Column I
  rule : Q → Column I → Q × Plan I

abbrev Control (Q I : Type) := Q × Option (Plan I × Column I)
abbrev Mark (I : Type) := Bool × Column I × Column I

def home (p : Q) : Control Q I := (p,none)
def active (p : Q) (a : Plan I) (v : Column I) : Control Q I := (p,some (a,v))

def send (p : Q) (a : Plan I) (first : Bool) (l v : Column I) : Control Q I × Mark I :=
  let z := select a v
  (active p a z, (first,l,z))

variable (D : Controller Q I)

def forward (s : Control Q I) (v : Column I) : Control Q I × Mark I :=
  match s.2 with
  | none =>
    let z := D.rule s.1 v
    send z.1 z.2 true (seed z.2) v
  | some (a,l) => send s.1 a false l v

def backward (s : Control Q I) (m : Mark I) : Control Q I × Column I :=
  match s.2 with
  | none => (s,blank)
  | some (a,r) =>
    (if m.1 then home s.1 else active s.1 a m.2.2,output a m.2.1 m.2.2 r)

def program : Program (Control Q I) (Column I) (Mark I) where
  start := home D.start
  answer s := if s.2.isSome then none else D.answer s.1
  input := D.input
  send := forward D
  edge s := forward D s blank
  back := backward

def startAt (q p : Q) (a : Plan I) (s : Data I) (j : Nat) : Control Q I :=
  if j = 0 then home q else active p a (prev a s j)

def endAt (p : Q) (a : Plan I) (s : Data I) (j : Nat) : Control Q I :=
  if j = 0 then home p else active p a (select a (column s j))

theorem send_at (q p : Q) (a : Plan I) (s : Data I) (j : Nat)
    (rule : D.rule q (column s 0) = (p,a)) :
    forward D (startAt q p a s j) (column s j) =
      (startAt q p a s (j+1),(decide (j = 0),prev a s j,select a (column s j))) := by
  cases j with
  | zero => simp [startAt,forward,home,rule,send,prev]
  | succ j => rfl

theorem back_at (p : Q) (a : Plan I) (s : Data I) (j : Nat) :
    backward (endAt p a s (j+1)) (decide (j = 0),prev a s j,select a (column s j)) =
      (endAt p a s j,column (apply a s) j) := by
  simp only [endAt,Nat.succ_ne_zero,if_false,active,backward,decide_eq_true_eq,update_column]

theorem round (q p : Q) (a : Plan I) (s : Data I) (j r : Nat)
    (rule : D.rule q (column s 0) = (p,a)) (h : fits s (j+r)) :
    step (program D) (startAt q p a s j) (columns s j r) =
      (endAt p a s j,columns (apply a s) j (r+1)) := by
  induction r generalizing j with
  | zero =>
    have e : column s j = blank := beyond h (by omega)
    have f : startAt q p a s (j+1) = endAt p a s (j+1) := by
      simp only [startAt,endAt,Nat.succ_ne_zero,if_false,prev,e,beyond h (show j+0 ≤ j+1 by omega)]
    have u := send_at D q p a s j rule
    rw [e,f] at u
    have v := back_at p a s j
    rw [e] at v
    simp [columns,step,sweep,close,program,u,v,List.range']
  | succ r ih =>
    have recStep := ih (j+1) (by rwa [show j+1+r = j+(r+1) by omega])
    rw [show columns s j (r+1) = column s j :: columns s (j+1) r by
      simp [columns,List.range']]
    rw [show columns (apply a s) j (r+1+1) =
        column (apply a s) j :: columns (apply a s) (j+1) (r+1) by simp [columns,List.range']]
    unfold step at recStep ⊢
    rw [sweep]
    simp only [show (program D).send = forward D from rfl,send_at D q p a s j rule,recStep]
    simp only [close,show (program D).back = backward from rfl,back_at]

theorem step_eq (q : Q) (s : Data I) (m : Nat) (h : fits s m) :
    let z := D.rule q (column s 0)
    step (program D) (home q) (columns s 0 m) =
      (home z.1,columns (apply z.2 s) 0 (m+1)) := by
  intro z
  exact round D q z.1 z.2 s 0 m rfl (by rwa [Nat.zero_add])

end ATL.Encoding.Listed.Relation.StackSweep
