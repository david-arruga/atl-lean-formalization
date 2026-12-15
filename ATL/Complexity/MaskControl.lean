import ATL.Complexity.PairCell

/-! Inspect a delimiter before its digit. A mismatch persists, but
both outcomes still traverse the whole framed window and return. -/
namespace ATL.Complexity.MaskControl
open PairCell WidthControl WidthPass MenuCarry CountControl DecisionLink TickPath

abbrev Q := Fin 8
def scan (ok active : Bool) : Q := if ok then (if active then 1 else 0)
  else (if active then 3 else 2)
def ret (b : Bool) : Q := if b then 4 else 5
def halt (b : Bool) : Q := if b then 6 else 7

def machine : Machine 8 72 where
  start := scan true false
  answer p := if p.val < 6 then none else some (p == 6)
  transition p z :=
    let (b,x,y) := read z
    let ok := decide (p.val < 2)
    let active := p == 1 || p == 3
    if p.val < 4 then
      if x == guardCell then ⟨ret ok,z,.right⟩
      else if x == zero then ⟨scan ok b,z,.left⟩
      else ⟨scan (ok && (!active || x == y)) active,z,.left⟩
    else if x == stopCell then ⟨halt (p == 4),z,.left⟩
    else ⟨p,z,.right⟩

structure Segment (s : Tape 72) (i : Int) (n : Nat) (p q : Q) : Prop where
  down : Path machine ⟨p,i,s⟩ n ⟨q,i-n,s⟩
  up : ∀ b, Path machine ⟨ret b,i-n+1,s⟩ n ⟨ret b,i+1,s⟩

variable {s : Tape 72} {i : Int} {n m : Nat} {p q r : Q}

theorem empty (p : Q) (i : Int) (s : Tape 72) : Segment s i 0 p p := by
  constructor
  · simp; exact .refl _
  · intro b; simp; exact .refl _

theorem append (a : Segment s i n p q) (b : Segment s (i-n) m q r) :
    Segment s i (n+m) p r := by
  constructor
  · rw [show i-((n+m : Nat) : Int) = i-n-m by omega]
    exact join a.down b.down
  · intro c
    rw [show i-((n+m : Nat) : Int)+1 = i-n-m+1 by omega,Nat.add_comm]
    exact join (b.up c) (a.up c)

theorem cell (ok active : Bool) {z : Cell} (atCell : s i = z)
    (cmd : machine.transition (scan ok active) z = ⟨q,z,.left⟩)
    (safe : (read z).2.1 ≠ stopCell) :
    Segment s i 1 (scan ok active) q := by
  constructor
  · exact InputCursor.unchanged (by cases ok <;> cases active <;> rfl) atCell cmd
  · intro b
    rw [show i-((1 : Nat) : Int)+1 = i by omega]
    apply InputCursor.unchanged (m := .right) _ atCell
    · cases b <;> simp +decide [machine,ret,safe]
    · cases b <;> rfl

theorem delimiter (ok active b : Bool) (atCell : s i = pack b zero zero) :
    Segment s i 1 (scan ok active) (scan ok b) := by
  apply cell ok active atCell
  · cases ok <;> cases active <;> simp +decide [machine,unpack,scan,guardCell,zero]
  · rw [unpack]; exact nofun

theorem unit (ok active b : Bool) (x y : Cell3) (hx : x = spent ∨ x = one)
    (atCell : s i = pack b x y) :
    Segment s i 1 (scan ok active) (scan (ok && (!active || x == y)) active) := by
  apply cell ok active atCell
  · rcases hx with rfl | rfl <;> cases ok <;> cases active <;>
      simp +decide [machine,unpack,scan,guardCell,zero,one,spent]
  · rw [unpack]; rcases hx with rfl | rfl <;> exact nofun

end ATL.Complexity.MaskControl
