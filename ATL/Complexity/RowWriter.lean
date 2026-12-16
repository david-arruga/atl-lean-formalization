import ATL.Complexity.RowExit
import ATL.Complexity.WidthCode

/-! The row controller retains the mask, the row handles and the
width. It reuses both scratch banks without clearing them. -/
namespace ATL.Complexity.RowWriter
open EndpointDirectory EndpointPair WordPath
open StrategicJob (Mode)
open PrefixMachine (Stack)
open WordISA (State)

inductive Reg (q : Nat) where
  | load (i b : Nat) (c : Cursor) (t : Stack)
  | read (i : Fin q) (b : Nat) (c : Cursor) (t : Stack) (v : State GuardCode.PC)
  | width (i : Fin q) (b : Nat) (c : Cursor) (t : Stack) (keep : Bool) (v : State WidthCode.PC)
  | walk (i : Fin q) (b w : Nat) (keep : Bool) (v : State WalkCode.PC)
  | exit (i : Fin q) (b r : Nat) (v : State RowExit.PC)
  | done (b : Nat) (c : Cursor)

variable {k q p : Nat} (d : Data q p) (a : Fin k → Bool)
  (s : RegionProgram.State) (mode : Mode) (m : Nat)

def row (i : Fin q) (b : Nat) (keep : Bool) := config d a (fun _ => keep) i m b

def tick : Reg q → Reg q
  | .load i b c t =>
    if h : i < q then .read ⟨i,h⟩ b c t (GuardCode.init s mode) else .done b c
  | .read i b c t v =>
    let g := GuardCode.cpu s i
    if g.halt v then
      let keep := v.f.v == 1
      .width i b c t keep (WidthCode.encode (row d a m i b keep) ⟨0,1⟩ WordISA.zero)
    else .read i b c t (g.tick v)
  | .width i b c t keep v =>
    let u := row d a m i b keep
    let g := WidthCode.cpu u
    if g.halt v then
      .walk i b v.f.j keep (WalkCode.encode u ⟨.down u.height 0,t,⟨c,0⟩⟩ WordISA.zero)
    else .width i b c t keep (g.tick v)
  | .walk i b w keep v =>
    let g := WalkCode.cpu (row d a m i b keep)
    if g.halt v then .exit i b v.f.v (RowExit.init w v.m)
    else .walk i b w keep (g.tick v)
  | .exit i b r v =>
    let g := RowExit.cpu i.val b
    if g.halt v then .load v.f.i v.f.j ⟨v.m.input,r⟩ (fun j => (v.m.ids j,v.m.bits j))
    else .exit i b r (g.tick v)
  | z => z

def check {α : Type} (g : Machine α) (B : Nat) (v : α) :=
  g.halt v = false → g.legal B v

def legal (B : Nat) : Reg q → Prop
  | .load i b c _ => i ≤ q ∧ q ≤ B ∧ b ≤ B ∧ c.left ≤ m ∧ m ≤ B
  | .read i _ _ _ v => check (GuardCode.cpu s i) B v
  | .width i b _ _ keep v => 8*m+k ≤ B ∧ check (WidthCode.cpu (row d a m i b keep)) (8*m+k) v
  | .walk i b _ keep v => 8*m+k ≤ B ∧ check (WalkCode.cpu (row d a m i b keep)) (8*m+k) v
  | .exit i b _ v => check (RowExit.cpu i.val b) B v
  | _ => False

def machine : Machine (Reg q) :=
  ⟨tick d a s mode m,legal d a s m,fun r => match r with | .done .. => true | _ => false⟩

def finish (u : IndexKernel.Input) : Reg q → EndpointWriter.Output
  | .done b c => ⟨b,c.mem⟩
  | _ => ⟨0,u⟩

end ATL.Complexity.RowWriter
