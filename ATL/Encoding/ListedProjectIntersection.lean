import ATL.Encoding.ListedProjectBound

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

/-! Each group has one selected proposal per player. Try every word of
the state width from all ones down to all zeros. A nonempty player
signature ensures unused codes cannot pass. Count distinct successes
up to two, including when a proposal repeats the same identifier. -/
inductive Grade where
  | zero | one | many
  deriving Repr, DecidableEq

def bump : Grade → Grade
  | .zero => .one
  | _ => .many

structure Flags where
  valid : Bool
  grade : Grade
  deriving Repr, DecidableEq

def hit (g : Flags) (b : Bool) : Flags :=
  if b then {g with grade := bump g.grade} else g

def close (g : Flags) : Flags := ⟨g.valid && g.grade == .one,.zero⟩

inductive Stage where
  | start | player (ok : Bool) | size (ok : Bool)
  | item (ok seen : Bool) | bit (ok seen equal : Bool)
  | back (ok seen : Bool) | reset (ok : Bool)
  | emit (ok : Bool) | sub (borrow : Bool) | rewind (last : Bool)
  | done
  deriving Repr, DecidableEq

abbrev CPU := Stage × Flags
abbrev State := Local.State CPU
abbrev Data := Stack.Bank Word

def action (p : Stage) (h : Stack.Bank Cell) : Stage × Stack.Bank Op :=
  match p with
  | .start => (if h.menu.isSome then .player true else .done,idle)
  | .player b => match h.player with
    | none => (.reset b,idle)
    | some _ => (.size b,{idle with player := .pop,usedPlayer := .push true})
  | .size b => match h.menu with
    | some true => (.size b,{idle with menu := .pop,left := .push true,size := .push true})
    | _ => (.item b false,{idle with menu := .pop,left := .push false})
  | .item b v => match h.size with
    | none => (.player (b && v),idle)
    | some _ => (.bit b v true,{idle with size := .pop})
  | .bit b v e => match h.right with
    | none => (.back b (v || e),idle)
    | some a => (.bit b v (e && h.menu == some a),
      {idle with menu := .pop,left := .push (h.menu.getD false),right := .pop,spent := .push a})
  | .back b v => match h.spent with
    | none => (.item b v,idle)
    | some a => (.back b v,{idle with spent := .pop,right := .push a})
  | .reset b => match h.usedPlayer with
    | none => (.emit b,idle)
    | some _ => (.reset b,{idle with usedPlayer := .pop,player := .push true})
  | .emit b => match h.right with
    | none => (.sub true,idle)
    | some a => (.emit b,{idle with right := .pop,spent := .push a,out := if b then .push a else .keep})
  | .sub b => match h.spent with
    | none => (.rewind b,idle)
    | some a => (.sub (b && !a),{idle with spent := .pop,right := .push (a ^^ b)})
  | .rewind last => match h.left with
    | none => (if last then .start else .player true,idle)
    | some a => (.rewind last,{idle with left := .pop,menu := if last then .keep else .push a})
  | .done => (.done,idle)

def flags (p : Stage) (g : Flags) (h : Stack.Bank Cell) : Flags :=
  match p with
  | .emit b => if h.right.isNone then hit g b else g
  | .rewind true => if h.left.isNone then close g else g
  | _ => g

def prog : Local.Program CPU where
  rule p h := let a := action p.1 h; ((a.1,flags p.1 p.2 h),a.2)
  final p := p.1 == .done

def st (p : Stage) (g : Flags) (s : Data) : State := ⟨(p,g),s⟩
def drive := Local.run prog

theorem join {x y z : State} {n t : Nat} (h : drive n x = y) (g : drive t y = z) :
    drive (n+t) x = z := by
  unfold drive at *
  rw [Forward.Local.add prog n t x,h,g]

theorem more {x y : State} {n : Nat} (h : drive n (Local.step prog x) = y) :
    drive (n+1) x = y := h

def data (w a u o : Word) (i j n : Nat) : Data :=
  {uniform [] with menu := w,left := a,right := u,out := o,player := marks i,usedPlayer := marks j,size := marks n}

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
