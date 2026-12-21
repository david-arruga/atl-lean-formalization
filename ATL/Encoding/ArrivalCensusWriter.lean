import ATL.Encoding.ArrivalCensusBound

/-! An executable writer with no slice parser. Validation still guards
all products. The caller reads only the original header and supplies
the widths and initial address at this stage. -/
namespace ATL.Encoding.Listed.Forward.Census
open Block

structure Header where
  players : Positive
  atoms : Positive
  keys : Positive
  point : Fin keys.val

def read (w : Word) : Option (Header × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,i) ← (index q.val).read c
  some (⟨k,p,q,s⟩,i)

def head (x : GameInput) : Header := ⟨x.players,x.atoms,x.states,x.start⟩

theorem read_eq (x : GameInput) : read (encodeGame x) = some (head x,suffix x) := by
  simp only [read,encodeGame,roundTrip,bind,Option.bind_some,head,seq_bits]
  rw [suffix,Feed.suffix]
  simp only [Slices.parts,List.flatMap_map]
  rfl

def count (N : Nat) (y : Header) (i : Word) :=
  Local.execute prog (budget N)
    (boot i y.atoms.val y.players.val y.keys.val (indexWidth y.keys.val))

theorem count_eq (x : GameInput) :
    count (encodeGame x).length (head x) (suffix x) = target x := by
  rw [count,Local.agrees]
  exact Local.extend _ (execution x).1 rfl (aggregate x)

def collect (y : Header) (u : Positive) (i : Fin u.val) (z : Feed.State) :=
  let refs := (List.finRange y.keys.val).flatMap (Field.dest y.keys.val).bits ++ z.aux.refs.reverse
  Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ refs ++ z.data.result.reverse ++ z.aux.input

def deliver (N : Nat) (y : Header) (u : Nat) (r : Word) : Option Word := do
  if h : y.point.val < u then
    let z := Feed.execute (Feed.budget N) (Feed.boot y.players.val y.atoms.val y.keys.val u r)
    guard (z.pc == .done)
    some (collect y ⟨u,Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩ ⟨y.point.val,h⟩ z)
  else none

def process (N : Nat) (y : Header) (i : Word) : Option Word := do
  let a := count N y i
  guard (a.pc == .done)
  let u := a.data.bits.length
  deliver N y u a.data.right

def write (w : Word) : Option Word := do
  guard (GameCost.answer (GameCost.scan w))
  let (y,i) ← read w
  process w.length y i

theorem process_eq (x : GameInput) :
    process (encodeGame x).length (head x) (suffix x) = some (Tape.assemble (Slices.view x)).1.1 := by
  have g : (target x).data.bits.length = (Slices.capacity (Slices.view x)).val :=
    Stack.unary_length _
  have f : (head x).point.val < (Slices.capacity (Slices.view x)).val :=
    Nat.lt_trans x.start.isLt (Ticket.start x)
  simp only [process,count_eq]
  simp only [g,guard,show ((target x).pc == PC.done) = true from rfl,if_true,
    pure,bind,Option.bind_some]
  rw [deliver,dif_pos f]
  have g' : Feed.execute (Feed.budget (encodeGame x).length)
      (Feed.boot (head x).players.val (head x).atoms.val (head x).keys.val
        (Slices.capacity (Slices.view x)).val (target x).data.right) = Feed.target x :=
    Feed.sufficient x
  rw [g',← Feed.collected]
  rfl

theorem same (w : Word) : write w = Shared.write w := by
  rw [write,(GameCost.validation w).1,← (Tape.output w).1,Tape.report,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h,read_eq]
    exact process_eq x

end ATL.Encoding.Listed.Forward.Census
