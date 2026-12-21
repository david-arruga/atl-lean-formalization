import ATL.Encoding.RelationWire
import ATL.Encoding.ListedHeaderWidth

/-! A serial syntax pass. Natural registers are unary stacks. Each rule tests
zero or a top bit and changes a live stack by at most one cell. Registers
that go out of scope at rejection or at the end of the signature are dead.
The cap is supplied as a fixed unary allowance. -/
namespace ATL.Encoding.Listed.Relation.Reader
open ATL.Complexity.IndexOrder

inductive Port where
  | left | mask | right
  deriving DecidableEq, Repr

structure Env where
  side : Port
  k : Nat
  p : Nat
  deriving Repr

structure Loop where
  env : Env
  rows : Nat
  deriving Repr

/-- After an index return to either the row loop or a membership loop. -/
inductive Return where
  | point (s : Loop)
  | member (s : Loop) (players proposals members : Nat)
  deriving Repr

def Return.port : Return → Port
  | .point s | .member s .. => s.env.side

inductive PC where
  | players (fuel k : Nat)
  | atoms (k p : Nat)
  | states (e : Env) (q : Nat)
  | build (e : Env) (todo done : Nat) (digits : Word)
  | carry (e : Env) (todo done : Nat) (digits : Word) (zeros : Nat)
  | unwind (e : Env) (todo done : Nat) (digits : Word) (zeros : Nat)
  | turn (s : Loop) (digits rev : Word)
  | index (ret : Return) (bound spent input : Word)
  | compare (ret : Return) (bound spent input : Word) (ok : Bool)
  | rows (s : Loop) (bound : Word)
  | labels (s : Loop) (bound : Word) (spent : Nat)
  | restore (s : Loop) (bound : Word) (spent : Nat)
  | menus (s : Loop) (bound : Word) (spent : Nat)
  | menu (s : Loop) (bound : Word) (spent n : Nat)
  | proposals (s : Loop) (bound : Word) (spent n : Nat)
  | proposal (s : Loop) (bound : Word) (spent n m : Nat)
  | members (s : Loop) (bound : Word) (spent n m : Nat)
  | reset (s : Loop) (bound : Word) (spent : Nat)
  | clear (e : Env) (bound : Word)
  | mask (k p spent : Nat)
  | rewind (k p spent : Nat)
  | eof | done
  deriving Repr

inductive Op where
  | fail
  | stay (next : PC)
  | take (port : Port) (next : PC)
  deriving Repr

def resumeAt (r : Return) (d : Word) : PC :=
  match r with
  | .point s => .rows s d
  | .member s i n m => .members s d i n m

/-- The order of the stacks is fixed by the phase. The index pass moves
one limit digit and one input bit per tick, then restores the limit while
comparing from the least significant end. -/
def rule (pc : PC) (x : Option Bool) : Op :=
  match pc with
  | .players f k => match x,f with
    | some true,f+1 => .take .left (.players f (k+1))
    | some false,_ => if k = 0 then .fail else .take .left (.atoms k 0)
    | _,_ => .fail
  | .atoms k p => match x with
    | some true => .take .left (.atoms k (p+1))
    | some false => if p = 0 then .fail else .take .left (.states ⟨.left,k,p⟩ 0)
    | none => .fail
  | .states e q => match x with
    | some true => .take e.side (.states e (q+1))
    | some false => match q with
      | 0 => .fail
      | n+1 => .take e.side (.build e n 1 [])
    | none => .fail
  | .build e 0 q d => .stay (.turn ⟨e,q⟩ (Wire.Pull.Header.pad d) [])
  | .build e (n+1) q d => .stay (.carry e n (q+1) d 0)
  | .carry e n q (true::d) z => .stay (.carry e n q d (z+1))
  | .carry e n q (false::d) z => .stay (.unwind e n q (true::d) z)
  | .carry e n q [] z => .stay (.unwind e n q [true] z)
  | .unwind e n q d (z+1) => .stay (.unwind e n q (false::d) z)
  | .unwind e n q d 0 => .stay (.build e n q d)
  | .turn s [] v => .stay (.index (.point s) v [] [])
  | .turn s (b::d) v => .stay (.turn s d (b::v))
  | .index r [] a b => .stay (.compare r [] a b true)
  | .index r (c::d) a b => match x with
    | none => .fail
    | some y => .take r.port (.index r d (c::a) (y::b))
  | .compare r d (c::a) (y::b) ok => .stay (.compare r (c::d) a b (update ok c y))
  | .compare r d [] [] true => .stay (resumeAt r d)
  | .compare .. => .fail
  | .rows ⟨e,0⟩ d => .stay (.clear e d)
  | .rows ⟨e,n+1⟩ d => .stay (.labels ⟨e,n⟩ d 0)
  | .labels ⟨⟨a,k,0⟩,j⟩ d i => .stay (.restore ⟨⟨a,k,0⟩,j⟩ d i)
  | .labels ⟨⟨a,k,p+1⟩,j⟩ d i => match x with
    | none => .fail
    | some _ => .take a (.labels ⟨⟨a,k,p⟩,j⟩ d (i+1))
  | .restore s d 0 => .stay (.menus s d 0)
  | .restore ⟨⟨a,k,p⟩,j⟩ d (i+1) => .stay (.restore ⟨⟨a,k,p+1⟩,j⟩ d i)
  | .menus ⟨⟨a,0,p⟩,j⟩ d i => .stay (.reset ⟨⟨a,0,p⟩,j⟩ d i)
  | .menus ⟨⟨a,k+1,p⟩,j⟩ d i => .stay (.menu ⟨⟨a,k,p⟩,j⟩ d (i+1) 0)
  | .menu s d i n => match x with
    | some true => .take s.env.side (.menu s d i (n+1))
    | some false => if n = 0 then .fail else .take s.env.side (.proposals s d i n)
    | none => .fail
  | .proposals s d i 0 => .stay (.menus s d i)
  | .proposals s d i (n+1) => .stay (.proposal s d i n 0)
  | .proposal s d i n m => match x with
    | some true => .take s.env.side (.proposal s d i n (m+1))
    | some false => .take s.env.side (.members s d i n m)
    | none => .fail
  | .members s d i n 0 => .stay (.proposals s d i n)
  | .members s d i n (m+1) => .stay (.index (.member s i n m) d [] [])
  | .reset s d 0 => .stay (.rows s d)
  | .reset ⟨⟨a,k,p⟩,j⟩ d (i+1) => .stay (.reset ⟨⟨a,k+1,p⟩,j⟩ d i)
  | .clear e (_::d) => .stay (.clear e d)
  | .clear ⟨.left,k,p⟩ [] => .stay (.mask k p 0)
  | .clear _ [] => .stay .eof
  | .mask 0 p i => .stay (.rewind 0 p i)
  | .mask (k+1) p i => match x with
    | none => .fail
    | some _ => .take .mask (.mask k p (i+1))
  | .rewind k p (i+1) => .stay (.rewind (k+1) p i)
  | .rewind k p 0 => .stay (.states ⟨.right,k,p⟩ 0)
  | .eof => if x.isSome then .fail else .stay .done
  | .done => .stay .done

end ATL.Encoding.Listed.Relation.Reader
