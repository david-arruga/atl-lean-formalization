import ATL.Encoding.ArrivalStackWriter
import ATL.Complexity.Machine

/-! A binary stack occupies positive integer cells. Cell zero is blank
and the head rests at the top. Pop erases. Push moves before writing.
Two local ticks suffice for any one operation, including on empty input. -/
namespace ATL.Encoding.Listed.Forward.Physical
open Complexity

abbrev Cell := Option Bool

structure Tape where
  head : Int
  cells : Int → Cell

def scan (t : Tape) := t.cells t.head

structure Command where
  write : Cell
  motion : Motion

def move (t : Tape) (cmd : Command) : Tape :=
  ⟨t.head+cmd.motion.offset,fun j => if j=t.head then cmd.write else t.cells j⟩

def cells : Word → Int → Cell
  | [],_ => none
  | b::s,j => if j = (s.length : Int)+1 then some b else cells s j

def place (s : Word) : Tape := ⟨s.length,cells s⟩

theorem top (s : Word) : scan (place s) = s.head? := by
  cases s <;> simp [scan,place,cells]

theorem outside (s : Word) (j : Int) (h : j ≤ 0 ∨ (s.length : Int) < j) : cells s j = none := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons] at h
    rw [cells,if_neg (by omega)]
    exact ih (by omega)

def beginOp : Stack.Op → Cell → Command
  | .keep,b => ⟨b,.stay⟩
  | .pop,none => ⟨none,.stay⟩
  | .pop,some _ => ⟨none,.left⟩
  | .push _,b => ⟨b,.right⟩

def endOp : Stack.Op → Cell → Command
  | .push b,_ => ⟨some b,.stay⟩
  | _,b => ⟨b,.stay⟩

theorem stay (t : Tape) : move t ⟨scan t,.stay⟩ = t := by
  cases t
  simp [scan,move,Motion.offset]
  funext j
  split <;> simp_all

theorem pop (b : Bool) (s : Word) :
    move (place (b::s)) ⟨none,.left⟩ = place s := by
  simp [place,move,Motion.offset]
  refine ⟨by omega,?_⟩
  funext j
  rw [cells]
  split
  · subst j
    exact (outside _ _ (by omega)).symm
  · rfl

theorem push (b : Bool) (s : Word) :
    let t := move (place s) ⟨scan (place s),.right⟩
    move t ⟨some b,.stay⟩ = place (b::s) := by
  simp [place,move,Motion.offset,scan]
  funext j
  rw [cells]
  by_cases e : j = s.length <;> simp [e]

theorem realize (op : Stack.Op) (s : Word) :
    let t := move (place s) (beginOp op (scan (place s)))
    move t (endOp op (scan t)) = place (Stack.update op s) := by
  cases op with
  | keep => simp only [beginOp,endOp,stay,Stack.update]
  | push b => exact push b s
  | pop =>
    cases s with
    | nil => exact (stay _).trans (stay _)
    | cons b s =>
      dsimp only [endOp]
      rw [stay,top]
      exact pop b s

end ATL.Encoding.Listed.Forward.Physical
