import ATL.Complexity.StrategicAnswer

/-! Negative controls on two states with one proposal per state.
Only this diagnostic changes the code. Each state has two possible
responses, so the empty coalition must handle both. -/
open ATL ATL.Complexity

private def variant (k : Nat) (player : Bool) (pc : WorkCode.PC) : WordISA.Ins WorkCode.PC :=
  match k,pc with
  | 1,.test => .jump (WorkCode.owner (!player))
  | 2,.original => .lt (.reg .u) .q .addr (WorkCode.owner (!player))
  | 3,.link => .jump .pop
  | 4,.reserve => .load .h .key (.reg .u) .grow
  | 5,.original => .jump .addr
  | 6,.down => .jump .link
  | _,_ => WorkCode.code player pc

def main : IO Unit := do
  let a : WordISA.Args := ⟨4,8,2,0,0⟩
  for k in [:7] do
    let mut wrong := 0
    let mut timeout := 0
    let mut badRead := 0
    let mut stack := 0
    for n in [:16] do
      for phase in [:5] do
        let safety := phase == 4
        let guard := fun i : Nat => safety || phase.testBit i
        let dest := fun i : Nat => (n.testBit i).toNat
        let response := fun i : Nat =>
          let y := if guard (i/2) then dest i else i/2
          if y == 0 then (0 : Fin 4) else 1
        let es : WorklistMap.Edges 4 :=
          [(0,2),(0,2),(1,3),(1,3),(2,response 0),(2,response 1),(3,response 2),(3,response 3)]
        let g := WordSolve.both (EndpointBanks.fromEdges es) 4 8 WordRegion.store
        for t in [:4] do
          let child := fun i : Nat => if i < 2 then (t.testBit i).toNat else 1
          let cpu := WordISA.machine a (variant k safety)
          let mut v := WorkFinish.start g child WordRegion.work
          for _ in [:WorkFinish.fuel a] do
            if cpu.halt v then break
            match v.pc with
            | .goal => if v.f.h ≥ 2 then badRead := badRead+1
            | _ => pure ()
            v := cpu.tick v
          if !cpu.halt v then
            timeout := timeout+1
          else
            let bits := fun i : Fin 2 => t.testBit i.val
            let ref := CounterSolve.run (n := 4) g (SparseSolve.owner 2 safety)
              (SparseSolve.target (WorkCode.goal safety bits)) WordRegion.work (3*4+2*8+2)
            if (List.range 13).any (fun j => v.m.tmp j != ref.w.stack j) then stack := stack+1
            for i in [:2] do
              let both := t.testBit (dest (2*i)) && t.testBit (dest (2*i+1))
              let expected := if safety then t.testBit i && both else t.testBit i || (guard i && both)
              if TemporalPorts.flip safety (v.m.ids i == 1) != expected then wrong := wrong+1
    let errors := wrong+timeout+badRead+stack
    unless (errors == 0) == (k == 0) do throw (IO.userError s!"control {k}")
    IO.println s!"variant={k} wrong={wrong} timeout={timeout} outside={badRead} stack={stack}"
