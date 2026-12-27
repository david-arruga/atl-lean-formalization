import ATL.Complexity.ATSReplayStacks

/-! Simulate any ordinary one-tape decider from copies of one Boolean stack.
The data track and the indicator tracks all store the unmodified input bit
on binary letters. Blank and work symbols are one-hot in the indicators. -/
namespace ATL.Complexity.ATSStack.Ordinary
open Encoding ATSOracleTape
variable {n a : Nat}

abbrev Track (a : Nat) := Bool × Option (Symbol a)
abbrev Control (n a : Nat) := Option (Fin n × Symbol a)

def code (s : Symbol a) (j : Option (Symbol a)) : Bool :=
  match s with
  | .input b => b
  | _ => decide (j = some s)

def decode (c : Option (Symbol a) → Option Bool) : Symbol a :=
  match c none with
  | none => .blank
  | some true => .input true
  | some false =>
    ((Listing.data (A := Symbol a)).find? fun s => (c (some s)).getD false).getD (.input false)

private theorem found (s : Symbol a) :
    ((Listing.data (A := Symbol a)).find? fun v => decide (some v = some s)) = some s := by
  cases e : (Listing.data (A := Symbol a)).find? (fun v => decide (some v = some s)) with
  | none =>
    have := List.find?_eq_none.mp e s (Listing.mem _)
    simp at this
  | some v => simpa using List.find?_some e

def stripe (xs : List (Symbol a)) (j : Option (Symbol a)) := xs.map fun s => code s j

theorem read (xs : List (Symbol a)) :
    decode (fun j => (stripe xs j).head?) = Cells.atDepth xs 0 := by
  cases xs with
  | nil => rfl
  | cons s xs =>
    cases s with
    | blank | work =>
      simp only [decode,stripe,List.map_cons,List.head?_cons,code,
        reduceCtorEq,decide_false,Option.getD_some,found]
      rfl
    | input b =>
      cases b
      · simp [decode,stripe,code,Cells.atDepth]
        rw [List.find?_eq_none.mpr (by simp)]
        rfl
      · rfl

theorem raw (w : Word) (j : Option (Symbol a)) :
    stripe (w.map Symbol.input) j = w := by
  simp [stripe,List.map_map,Function.comp_def,code]

def topsAt (s : Column (Track a) Bool) (b : Bool) : Symbol a := decode (fun j => s (b,j))

def editAt (s : Symbol a) (m : Motion) (k : Track a) : Op Bool :=
  match m,k.1 with
  | .left,false | .right,true => .pop
  | .left,true | .right,false => .push (code s k.2)
  | .stay,_ => .stay

def command (M : Machine n a) (p : Control n a) (c : Column (Track a) Bool) :
    Control n a × Edits (Track a) Bool :=
  match p with
  | none => (some (M.start,topsAt c true),fun k => if k.1 then .pop else .stay)
  | some (q,s) =>
    let i := M.transition q s
    let x := match i.move with
      | .left => topsAt c false
      | .right => topsAt c true
      | .stay => i.write
    (some (i.target,x),editAt i.write i.move)

def program (M : Machine n a) : Program (Control n a) (Track a) Bool where
  start := none
  answer p := p.bind (fun x => M.answer x.1)
  instruction := command M
  input k := if k.1 then some id else none

end ATL.Complexity.ATSStack.Ordinary
