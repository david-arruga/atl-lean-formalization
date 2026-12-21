import ATL.Encoding.ArrivalCachedCost

/-! Second pass after GameCost validation. Retain the successor bits
and the entire query suffix, without materializing either object. -/
namespace ATL.Encoding.Listed.Forward.Slices
open Block
variable {k p q : Nat}

structure Part (k p : Nat) where
  labels : Vector Bool p
  menus : Menus k
  dest : Word

def strip (r : GameRow k p q) : Part k p :=
  ⟨r.labels,r.menus,(tableBlock q r.menus).bits r.next⟩

def takeRow (k p q : Nat) (w : Word) : Option (Part k p × Word) := do
  let (v,t) ← readMask p w
  let (d,u) ← (positive.seq k).read t
  let n := entries d * indexWidth q
  some (⟨v,d,u.take n⟩,u.drop n)

theorem take_row (r : GameRow k p q) (w : Word) :
    takeRow k p q (r.bits ++ w) = some (strip r,w) := by
  simp only [takeRow,GameRow.bits,List.append_assoc,readMask_append,roundTrip,bind,
    Option.bind_some,← tableBlock_length r.menus r.next,List.take_left,List.drop_left,strip]

def takeRows (k p q : Nat) : Nat → Word → Option (List (Part k p) × Word)
  | 0,w => some ([],w)
  | n+1,w => do
    let (a,t) ← takeRow k p q w
    let (as,u) ← takeRows k p q n t
    some (a::as,u)

theorem take_rows (rs : List (GameRow k p q)) (w : Word) :
    takeRows k p q rs.length (rs.flatMap GameRow.bits ++ w) = some (rs.map strip,w) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,takeRows,take_row,ih,
      bind,Option.bind_some,List.map_cons]

structure Input where
  players : Positive
  atoms : Positive
  keys : Positive
  start : Fin keys.val
  rows : List (Part players.val atoms.val)
  query : Word

def parts (x : GameInput) := (List.finRange x.states.val).map fun s => strip (x.rows s)

def view (x : GameInput) : Input :=
  ⟨x.players,x.atoms,x.states,x.start,parts x,putTree x.formula []⟩

def read (w : Word) : Option Input := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rs,e) ← takeRows k.val p.val q.val q.val d
  some ⟨k,p,q,s,rs,e⟩

theorem read_view (x : GameInput) : read (encodeGame x) = some (view x) := by
  have h := take_rows ((List.finRange x.states.val).map x.rows) (putTree x.formula [])
  rw [List.length_map,List.length_finRange,List.flatMap_map,List.map_map] at h
  simp only [read,encodeGame,roundTrip,bind,Option.bind_some,seq_bits,rowBlock]
  rw [h]
  rfl

def parse (w : Word) := if GameCost.answer (GameCost.scan w) then read w else none

theorem parse_eq (w : Word) : parse w = (decodeGame w).map view := by
  rw [parse,(GameCost.validation w).1]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h]
    exact read_view x

end ATL.Encoding.Listed.Forward.Slices
