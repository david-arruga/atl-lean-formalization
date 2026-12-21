import ATL.Encoding.RelationGroupList

/-! A row transducer for stable grouping. Outer and inner copies use
the length-framed profile stream of Layer. The menu tape is the mask.
Outputs use one true tag per group and per destination, false to close
each list, and a terminated unary field for every destination. -/
namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Stack

inductive PC where
  | outer | header | key (ok : Bool) | action (member ok : Bool)
  | mask (ok : Bool) | candidate (ok : Bool)
  | inner | skip | pick (ok : Bool) | compare (member ok : Bool)
  | moreX (ok : Bool) | moreY (ok : Bool)
  | restore (ok : Bool) | reset (ok : Bool) | emit (ok : Bool)
  | profiles | destinations | release | drain | count | discard | advance | done
  deriving DecidableEq, Repr

def transfer (h : Bank (Option Bool)) : Bank Op :=
  {idle with menu := .pop,width := .push (h.menu.getD false)}

def restore (h : Bank (Option Bool)) : Bank Op :=
  {idle with width := .pop,menu := .push (h.width.getD false)}

def takeX (h : Bank (Option Bool)) : Bank Op :=
  {idle with action := .pop,usedAction := .push (h.action.getD false)}

def takeY (h : Bank (Option Bool)) : Bank Op :=
  {idle with right := .pop,pending := .push (h.right.getD false)}

def tag (b : Bool) : Bank Op := {idle with out := .push b}

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .outer => if h.left.isSome then (.header,idle) else (.drain,tag false)
  | .header => (if h.left == some true then p else .key true,{idle with left := .pop})
  | .key ok => match h.menu with
    | none => (.mask ok,idle)
    | some b => (.action b ok,transfer h)
  | .action b ok =>
    let a := h.left.getD false
    (if a then .action b (ok && b) else .key ok,{idle with left := .pop,usedAction := .push a})
  | .mask ok => if h.width.isSome then (p,restore h) else (.candidate ok,idle)
  | .candidate ok => match h.usedAction with
    | some b => (p,{idle with usedAction := .pop,action := .push b})
    | none => if ok then (.inner,tag true) else (.release,idle)
  | .inner => if h.right.isSome then (.skip,idle) else (.profiles,tag false)
  | .skip => (if h.right == some true then p else .pick true,takeY h)
  | .pick ok => match h.menu with
    | none => (.restore ok,idle)
    | some b => (.compare b ok,transfer h)
  | .compare b ok =>
    let a := h.action.getD false
    let c := h.right.getD false
    let next := match a,c with
      | true,true => p
      | false,false => .pick ok
      | true,false => .moreX (ok && !b)
      | false,true => .moreY (ok && !b)
    (next,{takeY h with action := .pop,usedAction := .push a})
  | .moreX ok => (if h.action == some true then p else .pick ok,takeX h)
  | .moreY ok => (if h.right == some true then p else .pick ok,takeY h)
  | .restore ok => if h.width.isSome then (p,restore h) else (.reset ok,idle)
  | .reset ok => match h.usedAction with
    | some b => (p,{idle with usedAction := .pop,action := .push b})
    | none => (.emit ok,if ok then tag true else idle)
  | .emit ok =>
    let b := h.dst.getD false
    (if b then p else .inner,{idle with dst := .pop,hits := .push b,out := if ok then .push b else .keep})
  | .profiles => match h.pending with
    | some b => (p,{idle with pending := .pop,right := .push b})
    | none => (.destinations,idle)
  | .destinations => match h.hits with
    | some b => (p,{idle with hits := .pop,dst := .push b})
    | none => (.release,idle)
  | .release => if h.action.isSome then (p,{idle with action := .pop}) else (.outer,idle)
  | .drain => if h.right.isSome then (.count,idle) else (.done,idle)
  | .count => if h.right == some true then (p,{idle with right := .pop,size := .push true})
      else (.discard,{idle with right := .pop})
  | .discard => if h.size.isSome then (p,{idle with right := .pop,size := .pop})
      else (.advance,idle)
  | .advance => (if h.dst == some true then p else .drain,{idle with dst := .pop})
  | .done => (p,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

def st (p : PC) (l m u a b y v d e o : Word) : Local.State PC :=
  ⟨p,{uniform [] with
    left := l, menu := m, width := u, action := a, usedAction := b
    right := y, pending := v, dst := d, hits := e, out := o}⟩

theorem join {x y z : Local.State PC} {t u : Nat}
    (a : Local.run prog t x = y) (b : Local.run prog u y = z) :
    Local.run prog (t+u) x = z := by rw [Local.add,a,b]

def push (w s : Word) := w.reverse ++ s

theorem push_append (x y o : Word) : push (x ++ y) o = push y (push x o) := by
  simp [push,List.append_assoc]

end ATL.Encoding.Listed.Relation.VM.Gather
