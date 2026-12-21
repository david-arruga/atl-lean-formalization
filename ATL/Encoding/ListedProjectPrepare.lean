import ATL.Encoding.ListedProjectBudget
import ATL.Encoding.ArrivalLocalSegment

namespace ATL.Encoding.Listed.Wire.Pull.Project.Prep
open Forward Header
variable {k p q : Nat}

/-! Copy menu headers while skipping their actual payloads. The driver
uses the same ten tapes as the selector plus a player count and a stack
of reversed arities. -/
inductive Mode where
  | fetch (p : PC) | header | done
  deriving DecidableEq, Repr

def call (p : PC) (h : Stack.Bank Cell) : Mode × Stack.Bank Stack.Op :=
  let v := rule p (Batch.narrow h)
  (.fetch v.1,Batch.extend v.2 .keep .keep .keep)

def advance (m : Mode) (s : Stack.Bank Cell) : Mode × Stack.Bank Stack.Op :=
  match m with
  | .fetch .load =>
    if s.size.isSome && s.pending.isNone then (.header,{Stack.idle with size := .pop})
    else call .load s
  | .header => match s.menu with
    | some true => (.header,{Stack.idle with menu := .pop,left := .push true,right := .push true,player := .push true})
    | _ => (.fetch (.slot true),{Stack.idle with menu := .pop,left := .push false,right := .push false})
  | .fetch (.done _) => match s.right with
    | some b => (.fetch (.done true),{Stack.idle with right := .pop,pending := .push b})
    | none => (.done,Stack.idle)
  | .fetch p => call p s
  | .done => (.done,Stack.idle)

def prog : Local.Program Mode := ⟨advance,fun m => m == .done⟩
abbrev State := Local.State Mode
def atPC (m : Mode) (s : Store) (w z : Word) : State :=
  ⟨m,Batch.extend s w z []⟩
def embed (a : Config) (w z : Word) := atPC (.fetch a.1) a.2 w z
def drive := Local.run prog

theorem join {x y z : State} {n t : Nat} (h : drive n x = y) (g : drive t y = z) :
    drive (n+t) x = z := by
  unfold drive at *
  rw [Forward.Local.add prog n t x,h,g]

theorem more {x y : State} {n : Nat} (h : drive n (Local.step prog x) = y) :
    drive (n+1) x = y := h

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
            have f := Batch.stays tail (by simp [step,rule,map,d,Batch.leaving])
            rw [e] at f
            contradiction
        simp only [embed,atPC,Local.step,prog,advance,Stack.top,Batch.extend,cond,
          Bool.false_eq_true,if_false]
        rfl
      · contradiction
    rw [e]
    exact ih endAt

theorem header (d i : Nat) (w a o v z : Word) :
    drive (d+1) (atPC .header (store q (putHeader d w) a [] [] o i) v z) =
      atPC (.fetch (.slot true)) (store q w (push (putHeader d []) a) [] [] o (i+d))
        (push (putHeader d []) v) z := by
  induction d generalizing i a v with
  | zero => rfl
  | succ d ih =>
    rw [show putHeader d.succ [] = [true] ++ putHeader d [] from rfl,
      push_append,push_append,show i+d.succ = i.succ+d by omega]
    apply more
    exact ih (i+1) (true::a) (true::v)

end ATL.Encoding.Listed.Wire.Pull.Project.Prep
