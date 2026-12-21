import ATL.Encoding.ArrivalBareTable

/-! Query-free source codec with no query token, length field or
external header. Parsing is auxiliary to the promised translation. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Block

structure Game where
  players : Positive
  atoms : Positive
  states : Positive
  start : Fin states.val
  rows : Fin states.val → GameRow players.val atoms.val states.val

def projectGame (x : GameInput) : Game :=
  ⟨x.players,x.atoms,x.states,x.start,x.rows⟩

def bits (x : Game) : Word :=
  positive.bits x.players ++ (positive.bits x.atoms ++ (positive.bits x.states ++
    ((index x.states.val).bits x.start ++
    (((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.rows))))

def readGame (w : Word) : Option (Game × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rows,e) ← ((rowBlock k.val p.val q.val).seq q.val).read d
  some (⟨k,p,q,s,rows⟩,e)

theorem readGame_iff (w : Word) (x : Game) (r : Word) :
    readGame w = some (x,r) ↔ w = bits x ++ r := by
  constructor
  · simp only [readGame, bind, Option.bind_eq_some_iff]
    rintro ⟨⟨k,a⟩,hk,⟨p,b⟩,hp,⟨q,c⟩,hq,⟨s,d⟩,hs,⟨rows,e⟩,hr,h⟩
    dsimp only at hp hq hs hr h
    cases h
    rw [(positive.exactRead ..).mp hk, (positive.exactRead ..).mp hp,
      (positive.exactRead ..).mp hq, ((index q.val).exactRead ..).mp hs,
      (((rowBlock k.val p.val q.val).seq q.val).exactRead ..).mp hr]
    simp [bits]
  · rintro rfl
    simp [bits, readGame, roundTrip]

theorem inputBits (x : GameInput) : source x = bits (projectGame x) := by
  have g : source x ++ putTree x.formula [] = bits (projectGame x) ++ putTree x.formula [] := by
    rw [input]
    simp only [bits,projectGame,encodeGame,List.append_assoc]
  exact List.append_cancel_right g

theorem read_source (x : GameInput) (v : Word) :
    readGame (source x ++ v) = some (projectGame x,v) := by
  rw [readGame_iff,inputBits]

end ATL.Encoding.Listed.Forward.Bare
