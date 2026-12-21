import ATL.Encoding.ListedProjectCost
import ATL.Encoding.ArrivalLayerHalt

namespace ATL.Encoding.Listed.Wire.Pull.Project.Batch
open Forward Header
variable {k p q : Nat}

/-! Consume the very records left by Layer.generated. The payload
counter separates profiles. During projection the remaining unary
actions and the counter stay on their original tapes. -/
inductive Mode where
  | start | length | carry | add | returns | transfer (pc : PC) | done | fault
  deriving DecidableEq, Repr

def extend (s : Bank α) (input tally pad : α) : Stack.Bank α :=
  ⟨s.src,s.archive,input,s.width,s.used,s.slots,s.items,s.digits,s.low,
    tally,s.actions,pad,pad,pad,s.out⟩

def narrow (s : Stack.Bank α) : Bank α :=
  ⟨s.menu,s.left,s.pending,s.action,s.usedAction,s.player,s.usedPlayer,
   s.width,s.spent,s.out⟩

def call (p : PC) (h : Stack.Bank Cell) : Mode × Stack.Bank Stack.Op :=
  let v := rule p (narrow h)
  (.transfer v.1,extend v.2 .keep .keep .keep)

def advance (m : Mode) (s : Stack.Bank Cell) : Mode × Stack.Bank Stack.Op :=
  match m with
  | .start => (if s.right.isSome then .length else .done,Stack.idle)
  | .length => match s.right with
    | some true => (.length,{Stack.idle with right := .pop,size := .push true})
    | _ => (.transfer .load,{Stack.idle with right := .pop})
  | .transfer .load =>
    if s.size.isSome && s.pending.isNone then
      (if s.right == some true then .carry else .transfer .field,
       {Stack.idle with right := .pop,size := .pop})
    else call .load s
  | .carry => match s.action with
    | some true => (.carry,{Stack.idle with action := .pop,usedAction := .push false})
    | some false => (.add,{Stack.idle with action := .pop})
    | none => (.add,Stack.idle)
  | .add => (.returns,{Stack.idle with action := .push true})
  | .returns => match s.usedAction with
    | none => (.transfer .load,Stack.idle)
    | some _ => (.returns,{Stack.idle with action := .push false,usedAction := .pop})
  | .transfer (.done true) => (.start,Stack.idle)
  | .transfer (.done false) => (.fault,Stack.idle)
  | .transfer p => call p s
  | .done => (.done,Stack.idle)
  | .fault => (.fault,Stack.idle)

def prog : Local.Program Mode := ⟨advance,fun m => m == .done⟩

abbrev State := Local.State Mode
def atPC (m : Mode) (s : Store) (w z : Word) : State :=
  ⟨m,extend s w z []⟩

def embed (a : Config) (w z : Word) := atPC (.transfer a.1) a.2 w z

def drive := Local.run prog

theorem join {x y z : State} {n t : Nat} (h : drive n x = y) (g : drive t y = z) :
    drive (n+t) x = z := by
  unfold drive at *
  rw [Forward.Local.add prog n t x,h,g]

theorem more {x y : State} {n : Nat} (h : drive n (Local.step prog x) = y) :
    drive (n+1) x = y := h

/-- After an empty action tape ends a projection, the original
controller can never return to its loader. -/
def leaving : PC → Prop
  | .rewind _ | .done _ => True
  | _ => False

theorem stays {a b n} (h : Steps a n b) (e : leaving a.1) : leaving b.1 := by
  induction h with
  | refl => exact e
  | @more a n b live _ ih =>
    apply ih
    rcases a with ⟨p,s⟩
    cases p <;> try contradiction
    cases h : s.archive.head? <;> simp [step,rule,map,h,leaving]

theorem lift {a b n} (h : Steps a n b) (w z : Word) (endAt : z = [] ∨ b.1 = .load) :
    drive n (embed a w z) = embed b w z := by
  induction h with
  | refl => rfl
  | @more a n b live tail ih =>
    apply more
    have e : Local.step prog (embed a w z) = embed (step a) w z := by
      rcases a with ⟨p,s⟩
      cases p <;> try rfl
      · have cond : (z.head?.isSome && s.actions.head?.isNone) = false := by
          rcases endAt with rfl|e
          · rfl
          cases d : s.actions.head? with
          | some => simp
          | none =>
            have f := stays tail (by simp [step,rule,map,d,leaving])
            rw [e] at f
            contradiction
        simp only [embed,atPC,Local.step,prog,advance,Stack.top,extend,cond,
          Bool.false_eq_true,if_false]
        rfl
      · contradiction
    rw [e]
    exact ih endAt

end ATL.Encoding.Listed.Wire.Pull.Project.Batch
