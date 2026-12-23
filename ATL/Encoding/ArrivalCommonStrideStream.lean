import ATL.Encoding.ArrivalCommonStrideBudget

/-! A stream of literal bits and register plans. Only metadata and
labels use literal bits in the row compiler. Plan operands are unary
counts followed by pairs of low-end first binary digits. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stream
open Stack Op Stride

inductive Command where
  | copy (v : Bool)
  | cell (p : Plan)
  deriving Repr, DecidableEq

def pairs : Word → Word → Word
  | x::a,y::b => true::x::y::pairs a b
  | _,_ => [false]

def code : Command → Word
  | .copy v => [false,v]
  | .cell p => true :: putHeader p.blocks (putHeader p.span
      (pairs (reg p.bits p.origin) (reg p.bits p.gap)))

def bits : Command → Word
  | .copy v => [v]
  | .cell p => p.word

inductive Control where
  | fetch | literal | blocks | span | pair | first | second | call (q : PC)
  | clear | erase | collect | reverse | done
  deriving Repr, DecidableEq

def takeBit := { idle with player := pop }

def rule : Control → Bank (Option Bool) → Control × Bank Op
  | .fetch,h =>
    match h.player with
    | none => (.reverse,idle)
    | some true => (.blocks,takeBit)
    | some false => (.literal,takeBit)
  | .literal,h => (.fetch,{ takeBit with usedPlayer := push (h.player.getD false) })
  | .blocks,h =>
    if h.player.getD false then (.blocks,{ takeBit with menu := push true })
    else (.span,takeBit)
  | .span,h =>
    if h.player.getD false then (.span,{ takeBit with width := push true })
    else (.pair,takeBit)
  | .pair,h =>
    if h.player.getD false then (.first,takeBit) else (.call .setup,takeBit)
  | .first,h => (.second,{ takeBit with left := push (h.player.getD false) })
  | .second,h => (.pair,{ takeBit with right := push (h.player.getD false) })
  | .call .done,_ => (.clear,idle)
  | .call q,h =>
    let t := Stride.rule q h
    (.call t.1,{ t.2 with player := keep, usedPlayer := keep })
  | .clear,h =>
    if h.width.isSome then (.clear,{ idle with width := pop }) else (.erase,idle)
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

def machine : Local.Program Control := ⟨rule,fun q => q == .done⟩

def embed (u o : Word) (x : Local.State PC) : Local.State Control :=
  ⟨.call x.pc,{ x.data with player := u, usedPlayer := o }⟩

theorem link (u o : Word) (x : Local.State PC) (h : prog.final x.pc = false) :
    Local.step machine (embed u o x) = embed u o (Local.step prog x) := by
  obtain ⟨q,d⟩ := x
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

end ATL.Encoding.Listed.Forward.Common.Restricted.Stream
