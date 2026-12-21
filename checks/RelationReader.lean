import ATL.Encoding.RelationLinear

namespace ATL.Checks.RelationReader
open Encoding Encoding.Listed Relation Reader

def run : Nat → State → Option (Nat × Option Logs)
  | 0,_ => none
  | n+1,s =>
    if halted s then some (0,s.map (·.2.2))
    else (run n (tick s)).map fun v => (v.1+1,v.2)

def trial (K : Nat) (w : Word) : Bool :=
  match run (13*w.length+2) (boot K w) with
  | none => false
  | some (t,out) => t ≤ 13*w.length+1 && t ≤ price w.length && out == Reader.read K w && out == (wanted K w).map (·.2.2)

def one : Block.Positive := ⟨1,by decide⟩
def three : Block.Positive := ⟨3,by decide⟩

def sample (k q r : Block.Positive) (empty : Bool) : Instance :=
  let f : Fin q.val → Row k.val 1 q.val := fun i =>
    ⟨#v[true],fun _ => if empty then [[]] else [[i,i],[i]],by intros; split <;> simp⟩
  let g : Fin r.val → Row k.val 1 r.val := fun i =>
    ⟨#v[false],fun _ => [[i]],by simp⟩
  ⟨⟨k,one,q,⟨q.val-1,by have := q.property; omega⟩,f⟩,
    Vector.ofFn (fun i => i.val % 2 == 0),r,⟨0,r.property⟩,g⟩

def variants (z : Instance) :=
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial (k+1) w &&
    trial k (w++[false]) && trial k (w++[true]) &&
    (List.range w.length).all fun i =>
      trial k (w.take i) && trial k (w.take i ++ [!w[i]?.getD false] ++ w.drop (i+1))

/-- info: true -/
#guard_msgs in
#eval [sample one three one false,sample three one three true,sample one one one false].all variants

/-- info: true -/
#guard_msgs in
#eval (List.finRange 33).all fun i =>
  let n := i.val
  trial 1 (pair.bits (sample one ⟨n+1,by omega⟩ ⟨33-n,by omega⟩ false))

/-- info: (true, true, true) -/
#guard_msgs in
#eval let w := pair.bits (sample one one one true)
      ((wanted 1 w).isSome,(limited 1 w false).1.isNone,trial 1 w)

def sweep : Nat → Word → Bool
  | 0,w => trial 3 w
  | n+1,w => trial 3 w && sweep n (false::w) && sweep n (true::w)

/-- info: true -/
#guard_msgs in
#eval sweep 16 []

end ATL.Checks.RelationReader
