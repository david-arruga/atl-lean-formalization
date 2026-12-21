import ATL.Encoding.RelationLinear
import ATL.Encoding.ArrivalStackParallel

/-! Lower the reader to the existing fifteen-stack bank. Register assignment:
menu is input, left/out/right are the three outputs. player and action hold
the signature, usedAction holds the unused allowance, pending and size hold
the unprocessed and processed state counts. usedPlayer is temporary unary
storage, dst and hits count proposals and members. width, spent and bits
hold the limit, its reversed prefix and the pending input digits. -/
namespace ATL.Encoding.Listed.Relation.Reader.Serial
open Forward.Stack
open Forward.Physical (Cell)

inductive Mode where
  | players | atoms | states (a : Port) | build (a : Port) | carry (a : Port)
  | unwind (a : Port) | turn (a : Port)
  | index (a : Port) (point : Bool)
  | compare (a : Port) (point ok : Bool)
  | rows (a : Port) | labels (a : Port) | restore (a : Port)
  | menus (a : Port) | menu (a : Port) | proposals (a : Port)
  | proposal (a : Port) | members (a : Port) | reset (a : Port)
  | clear (a : Port) | mask | rewind | eof | done | bad
  deriving Repr, DecidableEq

structure Order where
  pc : Mode
  ops : Bank Forward.Stack.Op := idle
  patch : Bool := false
  deriving Repr

def emit (a : Port) (x : Cell) (p : Mode) (s : Bank Forward.Stack.Op) : Order :=
  match x with
  | none => {pc := .bad}
  | some b =>
    let t : Bank Forward.Stack.Op := {s with menu := .pop}
    match a with
    | .left => {pc := p,ops := {t with left := .push b}}
    | .mask => {pc := p,ops := {t with out := .push b}}
    | .right => {pc := p,ops := {t with right := .push b}}

def dispatch (p : Mode) (h : Bank Cell) : Order :=
  let bad : Order := {pc := .bad}
  match p with
  | .players => match h.menu with
    | some true => if h.usedAction.isSome then
        emit .left h.menu p {idle with player := .push true,usedAction := .pop} else bad
    | some false => if h.player.isSome then emit .left h.menu .atoms idle else bad
    | none => bad
  | .atoms => match h.menu with
    | some true => emit .left h.menu p {idle with action := .push true}
    | some false => if h.action.isSome then emit .left h.menu (.states .left) idle else bad
    | none => bad
  | .states a => match h.menu with
    | some true => emit a h.menu p {idle with pending := .push true}
    | some false => if h.pending.isSome then
        emit a h.menu (.build a) {idle with pending := .pop,size := .push true} else bad
    | none => bad
  | .build a => if h.pending.isSome then
      ⟨.carry a,{idle with pending := .pop,size := .push true},false⟩
    else ⟨.turn a,{idle with spent := if h.spent.isSome then .keep else .push false},false⟩
  | .carry a => match h.spent with
    | some true => ⟨p,{idle with spent := .pop,usedPlayer := .push true},false⟩
    | some false => ⟨.unwind a,{idle with spent := .pop},true⟩
    | none => ⟨.unwind a,{idle with spent := .push true},false⟩
  | .unwind a => if h.usedPlayer.isSome then
      ⟨p,{idle with spent := .push false,usedPlayer := .pop},false⟩
    else {pc := .build a}
  | .turn a => match h.spent with
    | some b => ⟨p,{idle with spent := .pop,width := .push b},false⟩
    | none => {pc := .index a true}
  | .index a point => match h.width,h.menu with
    | none,_ => {pc := .compare a point true}
    | some c,some b => emit a h.menu p {idle with width := .pop,spent := .push c,bits := .push b}
    | _,_ => bad
  | .compare a point ok => match h.spent,h.bits with
    | some c,some b =>
      ⟨.compare a point (ATL.Complexity.IndexOrder.update ok c b),
       {idle with width := .push c,spent := .pop,bits := .pop},false⟩
    | none,none => if ok then {pc := if point then .rows a else .members a} else bad
    | _,_ => bad
  | .rows a => if h.size.isSome then ⟨.labels a,{idle with size := .pop},false⟩
    else {pc := .clear a}
  | .labels a => if h.action.isSome then
      emit a h.menu p {idle with action := .pop,usedPlayer := .push true}
    else {pc := .restore a}
  | .restore a => if h.usedPlayer.isSome then
      ⟨p,{idle with action := .push true,usedPlayer := .pop},false⟩
    else {pc := .menus a}
  | .menus a => if h.player.isSome then
      ⟨.menu a,{idle with player := .pop,usedPlayer := .push true},false⟩
    else {pc := .reset a}
  | .menu a => match h.menu with
    | some true => emit a h.menu p {idle with dst := .push true}
    | some false => if h.dst.isSome then emit a h.menu (.proposals a) idle else bad
    | none => bad
  | .proposals a => if h.dst.isSome then
      ⟨.proposal a,{idle with dst := .pop},false⟩ else {pc := .menus a}
  | .proposal a => match h.menu with
    | some true => emit a h.menu p {idle with hits := .push true}
    | some false => emit a h.menu (.members a) idle
    | none => bad
  | .members a => if h.hits.isSome then
      ⟨.index a false,{idle with hits := .pop},false⟩ else {pc := .proposals a}
  | .reset a => if h.usedPlayer.isSome then
      ⟨p,{idle with player := .push true,usedPlayer := .pop},false⟩
    else {pc := .rows a}
  | .clear a => if h.width.isSome then ⟨p,{idle with width := .pop},false⟩
    else {pc := if a == .left then .mask else .eof}
  | .mask => if h.player.isSome then
      emit .mask h.menu p {idle with player := .pop,usedPlayer := .push true}
    else {pc := .rewind}
  | .rewind => if h.usedPlayer.isSome then
      ⟨p,{idle with player := .push true,usedPlayer := .pop},false⟩
    else {pc := .states .right}
  | .eof => if h.menu.isSome then bad else {pc := .done}
  | .done | .bad => {pc := p}

def second (b : Bool) : Bank Forward.Stack.Op :=
  if b then {idle with spent := .push true} else idle

structure Config where
  pc : Mode
  data : Bank Word
  deriving Repr

def step (x : Config) : Config :=
  let c := dispatch x.pc (top x.data)
  ⟨c.pc,applyOps (applyOps x.data c.ops) (second c.patch)⟩

end ATL.Encoding.Listed.Relation.Reader.Serial
