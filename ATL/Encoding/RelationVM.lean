import ATL.Encoding.ArrivalLocalHalt
import ATL.Model.RelationMatrix

/-! A postfix machine for the synchronous relation test. The menu stack
contains instructions. The old matrix (left) and its reversed prefix
(right) are separate from the next matrix (out) and Boolean stack (bits).
Only a barrier can replace the old matrix. -/
namespace ATL.Encoding.Listed.Relation.VM
open Forward Stack

inductive PC where
  | fetch | tag | tag2 | tag3 | lit | gate | pop (both rhs : Bool) | push (bit : Bool)
  | seek | restore | erase | reverse | done | fault
  deriving DecidableEq, Repr

def combine (both a b : Bool) := if both then a && b else a || b

def skip : Bank Op := {idle with menu := .pop}

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .fetch => match h.menu with
    | none => (.done,idle)
    | some b => (if b then .tag else .seek,skip)
  | .tag => (if h.menu == some true then .tag2 else .lit,skip)
  | .tag2 => (if h.menu == some true then .tag3 else .gate,skip)
  | .tag3 => if h.menu == some true then (.erase,skip) else
    (.fetch,{skip with bits := .pop,out := .push (h.bits.getD false)})
  | .lit => (.fetch,{skip with bits := .push (h.menu.getD false)})
  | .gate => (.pop (h.menu.getD false) (h.bits.getD false),{skip with bits := .pop})
  | .pop both b => (.push (combine both (h.bits.getD false) b),{idle with bits := .pop})
  | .push b => (.fetch,{idle with bits := .push b})
  | .seek => match h.left,h.menu with
    | some b,some true => (.seek,{skip with left := .pop,right := .push b})
    | some b,some false => (.restore,{skip with bits := .push b})
    | _,_ => (.fault,idle)
  | .restore => match h.right with
    | some b => (p,{idle with right := .pop,left := .push b})
    | none => (.fetch,idle)
  | .erase => if h.left.isSome then (p,{idle with left := .pop}) else (.reverse,idle)
  | .reverse => match h.out with
    | some b => (p,{idle with out := .pop,left := .push b})
    | none => (.fetch,idle)
  | .done | .fault => (p,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done || p == .fault⟩
abbrev State := Local.State PC
abbrev run := Local.run prog

def state (p : PC) (w d a o v : Word) : State :=
  ⟨p,{uniform [] with menu := w,left := d,right := a,out := o,bits := v}⟩

def ready (w d o v : Word) := state .fetch w d [] o v

theorem join {x y z : State} {n t : Nat} (h : run n x = y) (g : run t y = z) :
    run (n+t) x = z := by unfold run at *; rw [Local.add,h,g]

theorem more {x y : State} {n : Nat} (h : run n (Local.step prog x) = y) :
    run (n+1) x = y := h

theorem seek (a d u w o v : Word) (b : Bool) :
    run (u.length+1) (state .seek (putHeader u.length w) (u ++ b::d) a o v) =
      state .restore w (b::d) (u.reverse ++ a) o (b::v) := by
  induction u generalizing a with
  | nil => rfl
  | cons c u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact more (ih (c::a))

theorem restore (a d w o v : Word) :
    run (a.length+1) (state .restore w d a o v) = ready w (a.reverse ++ d) o v := by
  induction a generalizing d with
  | nil => rfl
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact more (ih (b::d))

theorem lookup (w d o v : Word) (i : Nat) (b : Bool) (h : d[i]? = some b) :
    run (2*i+3) (ready (false::putHeader i w) d o v) = ready w d o (b::v) := by
  obtain ⟨j,e⟩ := List.getElem?_eq_some_iff.mp h
  have g := seek [] (d.drop (i+1)) (d.take i) w o v b
  have u := restore (d.take i).reverse (b :: d.drop (i+1)) w o (b::v)
  have f : d.take i ++ b :: d.drop (i+1) = d := by
    rw [← e,← List.drop_eq_getElem_cons j,List.take_append_drop]
  rw [List.length_take,Nat.min_eq_left (by omega),List.append_nil,f] at g
  rw [List.length_reverse,List.length_take,Nat.min_eq_left (by omega),List.reverse_reverse,f] at u
  rw [show 2*i+3 = (i+1)+(i+1)+1 by omega]
  exact more (join g u)

end ATL.Encoding.Listed.Relation.VM
