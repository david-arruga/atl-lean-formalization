import ATL.Encoding.RelationRepeatStage

/-! A comparison run from the original pair word. No driver transition
decodes a row, computes an address or installs a nonconstant word.
Each phase boundary only routes physical tapes. -/
namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Physical

abbrev Turn := Local.System Copies.PC
def turn (s : Tape) : Turn := ⟨.fetch .send,{Rows.blank with pending := s}⟩
def flip := Driver.localTape Copies.prog

def pairFlip : Driver (Turn × Turn) :=
  ⟨fun s => (flip.tick s.1,flip.tick s.2),fun s => flip.stopped s.1 && flip.stopped s.2⟩

def turnTime (x y : Word) := max (2*(x.length+1)) (2*(y.length+1))

theorem flipped (x y : Word) :
    pairFlip.First (turn (place x.reverse),turn (place y.reverse))
      (turnTime x y) (Copies.ready x,Copies.ready y) :=
  Driver.sync (Copies.halves x) (Copies.halves y)
    (Driver.localStable _ _ (Copies.halves x).stop) (Driver.localStable _ _ (Copies.halves y).stop)
    pairFlip Prod.mk (fun _ _ => rfl) (fun _ _ => rfl)

inductive State (K : Nat) (back : Bool) where
  | group (s : Indexed.State K)
  | count (i j x y o : Tape) (s : Cell.System RepeatCount.build)
  | menus (i j n w o : Tape) (s : Turn × Turn)
  | rounds (s : Stages.State back)
  | install (s : Turn)
  | execute (s : Local.System VM.PC)
  | reject

variable {K : Nat} {back : Bool}

def forward : Indexed.State K → State K back
  | .join f (.done _ _ x) (.done _ _ y) =>
    .count f.left f.right x y f.seed.tapes.out
      (Cell.launch RepeatCount.build f.seed.tapes.player (place []) f.seed.tapes.usedPlayer (place []))
  | _ => .reject

def programTape (x : Tape) : Local.System VM.PC :=
  ⟨.fetch .fetch,{Rows.blank with menu := x}⟩

def tick : State K back → State K back
  | .group s => if Indexed.stopped s then forward s else .group (Indexed.tick s)
  | .count i j x y o s =>
    if (Cell.device RepeatCount.build).stopped s then
      .menus i j s.tapes.out s.tapes.width o (turn x,turn y)
    else .count i j x y o ((Cell.device RepeatCount.build).tick s)
  | .menus i j n w o s =>
    if pairFlip.stopped s then .rounds (.more i j n s.1.tapes.left s.2.tapes.left w o)
    else .menus i j n w o (pairFlip.tick s)
  | .rounds s =>
    if Stages.stopped s then
      match s with
      | .point v => .install (turn v.tapes.out)
      | _ => .reject
    else .rounds (Stages.tick s)
  | .install s =>
    if flip.stopped s then .execute (programTape s.tapes.left)
    else .install (flip.tick s)
  | .execute s => .execute (Local.pulse VM.prog s)
  | .reject => .reject

def stopped : State K back → Bool
  | .execute s => Local.stopped VM.prog s.phase
  | .reject => true
  | _ => false

def machine (K : Nat) (back : Bool) : Driver (State K back) := ⟨tick,stopped⟩
def start (K : Nat) (back : Bool) (w : Word) : State K back := .group (Indexed.start K w)

def finish (z : Instance) : State K back :=
  .execute (Local.install (VM.out (Initial.left z) (Initial.right z) back z.left.start z.point))

def target (K : Nat) (back : Bool) (w : Word) : State K back :=
  match Validation.permitted K w with
  | none => .reject
  | some z => finish z

def result : State K back → Option Bool
  | .execute s => Physical.scan s.tapes.bits
  | _ => none

end ATL.Encoding.Listed.Relation.VM.Pipeline
