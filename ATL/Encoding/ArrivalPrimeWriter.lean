import ATL.Encoding.ArrivalPrimeBound

/-! The driver passes the actual stacks on to the directory control.
The header and output join are functional at this checkpoint. -/
namespace ATL.Encoding.Listed.Forward.Prime
open Slices

def enter (s : Stack.Bank Word) : Feed.State :=
  ⟨.next,⟨s.right,[],s.menu,s.usedPlayer,s.player,s.width,[],[],[],[]⟩,
    ⟨Stack.uniform [],[],s.action,[],s.hits,[]⟩⟩

theorem entry (x : GameInput) : enter (ready x).data = Feed.start x := rfl

def run (N : Nat) (y : Census.Header) (i : Word) :=
  Local.execute prog (budget N) (boot i y.atoms.val y.players.val y.keys.val)

theorem run_eq (x : GameInput) :
    run (encodeGame x).length (Census.head x) (Census.suffix x) = ready x := by
  rw [run,Local.agrees]
  exact Local.extend _ (execution x).1 rfl (aggregate x)

def deliver (y : Census.Header) (u : Nat) (z : Feed.State) : Option Word :=
  if h : y.point.val < u then
    some (Census.collect y ⟨u,Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩ ⟨y.point.val,h⟩ z)
  else none

def process (N : Nat) (y : Census.Header) (i : Word) : Option Word := do
  let a := run N y i
  guard (a.pc == .done)
  let z := Feed.execute (Feed.budget N) (enter a.data)
  guard (z.pc == .done)
  deliver y a.data.bits.length z

def write (w : Word) : Option Word := do
  guard (GameCost.answer (GameCost.scan w))
  let (y,i) ← Census.read w
  process w.length y i

theorem ok (x : GameInput) :
    process (encodeGame x).length (Census.head x) (Census.suffix x) =
      some (Tape.assemble (view x)).1.1 := by
  have g : (ready x).data.bits.length = total x := Stack.unary_length _
  have f : (Census.head x).point.val < total x := Nat.lt_trans x.start.isLt (Ticket.start x)
  simp only [process,run_eq,entry,Feed.sufficient,g,guard,
    show ((ready x).pc == PC.done) = true from rfl,
    show ((Feed.target x).pc == Feed.PC.done) = true from rfl,if_true,pure,bind,Option.bind_some]
  rw [deliver,dif_pos f,← Feed.collected]
  rfl

theorem same (w : Word) : write w = Shared.write w := by
  rw [write,(GameCost.validation w).1,← (Tape.output w).1,Tape.report,Slices.parse_eq]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    rw [(decodeGame_iff ..).mp h,Census.read_eq]
    exact ok x

theorem bound (x : GameInput) :
    let N := (encodeGame x).length
    2*time x + 2*Feed.time x ≤ 264*N^3 + 138*N^2 + 126*N + 40 := by
  have a := aggregate x
  have b := Feed.aggregate x
  unfold budget at a
  unfold Feed.budget at b
  dsimp only
  omega

end ATL.Encoding.Listed.Forward.Prime
