import ATL.Encoding.ArrivalStackModel

/-! A fixed transition rule for menu serialization. The only persistent
control information is a phase and an optional Boolean. -/
namespace ATL.Encoding.Listed.Forward.Stack
open Op

def idle := uniform Op.keep

def advance (b : Bool) : Bank Op := { idle with right := pop, left := push b }

def choose (f : Option Bool) (s : Bank (Option Bool)) (b : Bool) : CPU × Bank Op :=
  let move := { advance b with size := pop }
  match f, s.player, s.action, b with
  | some v,_,_,_ => (⟨.body,some v⟩,move)
  | none,some _,_,false => (⟨.body,none⟩,{ move with player := pop, usedPlayer := push true })
  | none,some _,_,true => (⟨.body,none⟩,move)
  | none,none,i,false => (⟨.body,some i.isNone⟩,move)
  | none,none,none,true => (⟨.body,some false⟩,move)
  | none,none,some _,true => (⟨.body,none⟩,{ move with action := pop, usedAction := push true })

def rule : Rule := fun cpu s =>
  match cpu.mode with
  | .load =>
    match s.menu with
    | none => (⟨.done,none⟩,idle)
    | some true => (cpu,{ idle with menu := pop, pending := push true, out := push true })
    | some false => (⟨.ask,none⟩,{ idle with menu := pop, out := push false })
  | .ask =>
    match s.pending,s.action with
    | some _,_ => (⟨.header,none⟩,{ idle with pending := pop })
    | none,some _ => (cpu,{ idle with action := pop })
    | none,none => (⟨.load,none⟩,{ idle with player := push true })
  | .header =>
    match s.right,s.size with
    | none,none => (⟨.rewind,none⟩,idle)
    | some true,_ => (cpu,{ advance true with size := push true })
    | some false,_ => (⟨.body,none⟩,advance false)
    | _,_ => (⟨.fault,none⟩,idle)
  | .body =>
    match s.size,s.right with
    | none,_ => (⟨.tag,cpu.flag⟩,{ idle with hits := if cpu.flag.getD false then push true else keep })
    | some _,some b => choose cpu.flag s b
    | _,_ => (⟨.fault,none⟩,idle)
  | .tag =>
    match s.width,s.right with
    | none,_ => (⟨.reset,none⟩,idle)
    | some _,some b => (cpu,{ advance b with width := pop, spent := push true, bits := if cpu.flag.getD false then push b else keep })
    | _,_ => (⟨.fault,none⟩,idle)
  | .reset =>
    match s.spent,s.usedPlayer,s.usedAction with
    | some _,_,_ => (cpu,{ idle with width := push true, spent := pop })
    | none,some _,_ => (cpu,{ idle with player := push true, usedPlayer := pop })
    | none,none,some _ => (cpu,{ idle with action := push true, usedAction := pop })
    | none,none,none => (⟨.header,none⟩,idle)
  | .rewind =>
    match s.left with
    | some b => (cpu,{ idle with left := pop, right := push b })
    | none => (⟨.finish,none⟩,idle)
  | .finish => (⟨.turn,none⟩,idle)
  | .turn =>
    match s.bits with
    | none => (⟨.count,none⟩,idle)
    | some b => (cpu,{ idle with bits := pop, dst := push b })
  | .count =>
    match s.hits with
    | none => (⟨.send,none⟩,{ idle with out := push false })
    | some _ => (cpu,{ idle with hits := pop, out := push true })
  | .send =>
    match s.dst with
    | none => (⟨.ask,none⟩,{ idle with action := push true })
    | some b => (cpu,{ idle with dst := pop, out := push b })
  | .done | .fault => (cpu,idle)

end ATL.Encoding.Listed.Forward.Stack
