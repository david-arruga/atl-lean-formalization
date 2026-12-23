import ATL.Encoding.ArrivalCommonStrideEstimate

/-! A row driver whose input contains no precomputed products. Two
stacks survive each setup and cell call, holding unread instructions
and the reversed prefix. A length-free paired code loads each operand. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
open Stack Op

structure Request where
  p : Setup.Args
  hx : p.x < p.domain
  hy : p.y < p.domain

inductive Command where
  | copy (v : Bool)
  | cell (r : Request)

def frame : Word → Word
  | [] => [false]
  | b::w => true::b::frame w

def code : Command → Word
  | .copy b => [false,b]
  | .cell r => true :: putHeader (indexWidth r.p.domain) (frame r.p.source.reverse)

def bits : Command → Word
  | .copy b => [b]
  | .cell r => (Setup.target r.p).word

inductive PC where
  | fetch | literal | pad | read | digit | call (q : Setup.PC)
  | clear | erase | collect | reverse | done
  deriving Repr, DecidableEq

def take := { idle with left := pop }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .fetch,h =>
    match h.left with
    | none => (.reverse,idle)
    | some true => (.pad,take)
    | some false => (.literal,take)
  | .literal,h => (.fetch,{ take with usedPlayer := push (h.left.getD false) })
  | .pad,h =>
    if h.left.getD false then (.pad,{ take with action := push false, right := push false })
    else (.read,take)
  | .read,h =>
    (if h.left.getD false then .digit else .call (.product .blocks .init),take)
  | .digit,h => (.read,{ take with player := push (h.left.getD false) })
  | .call (.emit .done),_ => (.clear,idle)
  | .call q,h =>
    let z := Setup.rule q h
    (.call z.1,{ z.2 with left := keep, usedPlayer := keep })
  | .clear,h =>
    if h.spent.isSome then (.clear,{ idle with spent := pop }) else (.erase,idle)
  | .erase,h =>
    if h.bits.isSome then (.erase,{ idle with bits := pop, dst := pop }) else (.collect,idle)
  | .collect,h =>
    match h.hits with
    | some v => (.collect,{ idle with hits := pop, usedPlayer := push v })
    | none => (.fetch,idle)
  | .reverse,h =>
    match h.usedPlayer with
    | some v => (.reverse,{ idle with usedPlayer := pop, out := push v })
    | none => (.done,idle)
  | .done,_ => (.done,idle)

def machine : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (u o : Word) (x : Local.State Setup.PC) : Local.State PC :=
  ⟨.call x.pc,{ x.data with left := u, usedPlayer := o }⟩

set_option maxHeartbeats 1500000 in
theorem link (u o : Word) (x : Local.State Setup.PC) (h : Setup.prog.final x.pc = false) :
    Local.step machine (embed u o x) = embed u o (Local.step Setup.prog x) := by
  obtain ⟨q,d⟩ := x
  cases q with
  | product j c => cases j <;> cases c <;> rfl
  | convert f c => cases f <;> cases c <;> rfl
  | drain => rfl
  | emit q =>
    cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

end ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
