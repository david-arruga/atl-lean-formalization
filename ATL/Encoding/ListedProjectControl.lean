import ATL.Encoding.ArrivalStackTape
import ATL.Encoding.ListedProfileWalk

/-! Local projection of listed ATS menus (LMO08 Theorem 4.2(4)).
The source uses the existing unary counts and fixed-width identifiers.
Actions arrive as zero-terminated streams of (one, bit) pairs, high bit
first. An empty actions tape ends the traversal. -/
namespace ATL.Encoding.Listed.Wire.Pull.Project
open Forward.Stack

structure Bank (α : Type) where
  src : α
  archive : α
  actions : α
  digits : α
  low : α
  slots : α
  items : α
  width : α
  used : α
  out : α
  deriving Repr, DecidableEq

def map (f : α → β) (s : Bank α) : Bank β :=
  ⟨f s.src,f s.archive,f s.actions,f s.digits,f s.low,f s.slots,f s.items,
   f s.width,f s.used,f s.out⟩

def zip (f : α → β → γ) (s : Bank α) (t : Bank β) : Bank γ :=
  ⟨f s.src t.src,f s.archive t.archive,f s.actions t.actions,f s.digits t.digits,
   f s.low t.low,f s.slots t.slots,f s.items t.items,f s.width t.width,
   f s.used t.used,f s.out t.out⟩

inductive PC where
  | load | digit | field | slot (found : Bool)
  | borrow | turn | back (hit : Bool)
  | size (found copy : Bool) | item (found copy : Bool)
  | bit (found copy : Bool) | reset (found copy : Bool)
  | clear (found : Bool) | rewind (ok : Bool) | done (ok : Bool)
  deriving Repr, DecidableEq

abbrev Cell := Option Bool
abbrev Store := Bank Word

def hold : Bank Op :=
  ⟨.keep,.keep,.keep,.keep,.keep,.keep,.keep,.keep,.keep,.keep⟩

def readBit (b copy : Bool) : Bank Op :=
  { hold with src := .pop, archive := .push b, out := if copy then .push b else .keep }

def rule (p : PC) (h : Bank Cell) : PC × Bank Op :=
  match p with
  | .load => match h.actions with
    | none => (.rewind true,hold)
    | some b => (if b then .digit else .field,{hold with actions := .pop})
  | .digit => (.load,{hold with actions := .pop, digits := .push (h.actions.getD false)})
  | .field => match h.src with
    | some true => (.field,{readBit true false with slots := .push true})
    | _ => (.slot false,readBit false false)
  | .slot f => match h.slots with
    | none => (.clear f,hold)
    | some _ => (if f then .size true false else .borrow,{hold with slots := .pop})
  | .borrow => match h.digits with
    | none => (.back true,hold)
    | some b => (if b then .turn else .borrow,{hold with digits := .pop, low := .push (!b)})
  | .turn => (.back false,hold)
  | .back b => match h.low with
    | none => (.size b b,hold)
    | some a => (.back b,{hold with low := .pop, digits := .push a})
  | .size f c => match h.src with
    | some true => (.size f c,{readBit true c with items := .push true})
    | _ => (.item f c,readBit false c)
  | .item f c => match h.items with
    | none => (.slot f,hold)
    | some _ => (.bit f c,{hold with items := .pop})
  | .bit f c => match h.width with
    | none => (.reset f c,hold)
    | some _ => (.bit f c,{readBit (h.src.getD false) c with width := .pop, used := .push true})
  | .reset f c => match h.used with
    | none => (.item f c,hold)
    | some _ => (.reset f c,{hold with used := .pop, width := .push true})
  | .clear f => match h.digits with
    | none => (if f then .load else .rewind false,hold)
    | some _ => (.clear f,{hold with digits := .pop})
  | .rewind ok => match h.archive with
    | none => (.done ok,hold)
    | some b => (.rewind ok,{hold with archive := .pop, src := .push b})
  | .done ok => (.done ok,hold)

abbrev Config := PC × Store

def step (m : Config) : Config :=
  let r := rule m.1 (map List.head? m.2)
  (r.1,zip update r.2 m.2)

def answer : PC → Option Bool
  | .done ok => some ok
  | _ => none

/-- All source configurations of the segment are live. -/
inductive Steps : Config → Nat → Config → Prop where
  | refl (a) : Steps a 0 a
  | more {a n b} : answer a.1 = none → Steps (step a) n b → Steps a (n+1) b

theorem Steps.join {a b c n t} (ab : Steps a n b) (bc : Steps b t c) :
    Steps a (n+t) c := by
  induction ab with
  | refl => simpa
  | more h _ ih => rw [Nat.succ_add]; exact .more h (ih bc)

theorem once (a : Config) (h : answer a.1 = none) : Steps a 1 (step a) :=
  .more h (.refl _)

def marks (n : Nat) : Word := List.replicate n true

theorem marks_succ (n : Nat) : marks (n+1) = true :: marks n :=
  List.replicate_succ

end ATL.Encoding.Listed.Wire.Pull.Project
