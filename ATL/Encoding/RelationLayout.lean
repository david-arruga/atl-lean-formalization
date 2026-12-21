import ATL.Encoding.RelationBank

namespace ATL.Encoding.Listed.Relation.Reader.Serial
open Forward.Stack

def bars : Nat → Word
  | 0 => []
  | n+1 => true :: bars n

def frame (g : Bank Word) (w : Word) (o : Logs) (pc : Mode) (e : Env)
    (j : Nat := 0) (d : Word := []) (i n m todo : Nat := 0)
    (a b : Word := []) : Config :=
  ⟨pc,⟨w,o.left,o.right,d,a,bars e.k,bars i,bars e.p,g.usedAction,
    bars j,bars todo,b,bars n,bars m,o.mask⟩⟩

def retFrame (g : Bank Word) (w : Word) (o : Logs) (f : Port → Bool → Mode)
    (r : Return) (d a b : Word) : Config :=
  match r with
  | .point s => frame g w o (f s.env.side true) s.env s.rows d 0 0 0 0 a b
  | .member s i n m => frame g w o (f s.env.side false) s.env s.rows d i n m 0 a b

/-- Only the unused allowance may be dirty during active parsing. At EOF
the counters are dead. On failure every stack may retain its contents. -/
def pack (g : Bank Word) (s : State) : Config :=
  match s with
  | none => ⟨.bad,g⟩
  | some (p,w,o) => match p with
    | .players f k => frame {g with usedAction := bars f} w o .players ⟨.left,k,0⟩
    | .atoms k p => frame g w o .atoms ⟨.left,k,p⟩
    | .states e q => frame g w o (.states e.side) e (todo := q)
    | .build e n q d => frame g w o (.build e.side) e q [] 0 0 0 n d
    | .carry e n q d z => frame g w o (.carry e.side) e q [] z 0 0 n d
    | .unwind e n q d z => frame g w o (.unwind e.side) e q [] z 0 0 n d
    | .turn s d v => frame g w o (.turn s.env.side) s.env s.rows v (a := d)
    | .index r d a b => retFrame g w o .index r d a b
    | .compare r d a b ok => retFrame g w o (fun t point => .compare t point ok) r d a b
    | .rows s d => frame g w o (.rows s.env.side) s.env s.rows d
    | .labels s d i => frame g w o (.labels s.env.side) s.env s.rows d i
    | .restore s d i => frame g w o (.restore s.env.side) s.env s.rows d i
    | .menus s d i => frame g w o (.menus s.env.side) s.env s.rows d i
    | .menu s d i n => frame g w o (.menu s.env.side) s.env s.rows d i n
    | .proposals s d i n => frame g w o (.proposals s.env.side) s.env s.rows d i n
    | .proposal s d i n m => frame g w o (.proposal s.env.side) s.env s.rows d i n m
    | .members s d i n m => frame g w o (.members s.env.side) s.env s.rows d i n m
    | .reset s d i => frame g w o (.reset s.env.side) s.env s.rows d i
    | .clear e d => frame g w o (.clear e.side) e 0 d
    | .mask k p i => frame g w o .mask ⟨.mask,k,p⟩ 0 [] i
    | .rewind k p i => frame g w o .rewind ⟨.mask,k,p⟩ 0 [] i
    | .eof => ⟨.eof,{g with menu := w,left := o.left,right := o.right,out := o.mask}⟩
    | .done => ⟨.done,{g with menu := w,left := o.left,right := o.right,out := o.mask}⟩

def Sim (g : Bank Word) (s : State) :=
  let v := step (pack g s)
  v = pack v.data (tick s)

theorem initial (K : Nat) (w : Word) :
    pack (uniform []) (boot K w) =
      ⟨.players,{uniform [] with menu := w,usedAction := bars K}⟩ := rfl

end ATL.Encoding.Listed.Relation.Reader.Serial
