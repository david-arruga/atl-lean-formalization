import ATL.Complexity.NextAnswer

/-! Negative controls for X. Vary four responses over two states.
Observe both result bits and side effects on the same initial bank.
Only this diagnostic substitutes individual instructions. -/
open ATL.Complexity
open NextCode WordISA

def mutant (k : Nat) (p : PC) : Ins PC :=
  match k,p with
  | 1,.cutoff => .jump .address
  | 2,.combine true => .calc .v .either (.reg .v) (.reg .h) (.link true)
  | 3,.combine false => .calc .v .both (.reg .v) (.reg .h) (.link false)
  | 4,.temp => .load .h .tmp (.reg .i) (.combine false)
  | 5,.result => .save .bits (.reg .i) (.reg .v) (.inc false)
  | 6,.finish => .jump .done
  | _,p => code p

def main : IO Unit := do
  for k in [:7] do
    let mut bad := 0
    let mut midBad := 0
    let mut frame := 0
    let mut stack := 0
    let mut extra := 0
    for table in [:16] do
      let targets := fun j : Nat => (table.testBit j).toNat
      let es := [(0,2),(0,2),(1,3),(1,3),(2,targets 0),(2,targets 1),(3,targets 2),(3,targets 3)]
      let a : Args := ⟨4,8,2,1,1⟩
      for u in [:4] do
        let child := fun j => (u.testBit j).toNat
        let b := fun j => if j < 2 then child j else 1
        let mem : Mem := ⟨WordRegion.input es,WordRegion.blank,fun _ => 0,b,fun _ => 1⟩
        let cpu := machine a (mutant k)
        let mut v := NextCall.init mem
        for _ in [:NextExecution.fuel a] do
          if cpu.halt v then break
          match v.pc with
          | .child => if v.f.u ≥ 2 then extra := extra+1
          | _ => pure ()
          v := cpu.tick v
        unless cpu.halt v do throw (IO.userError "timeout")
        for i in [:2] do
          let yes := (u.testBit (targets (2*i)) && u.testBit (targets (2*i+1))).toNat
          if v.m.bits (2+i) != yes then bad := bad+1
          if v.m.tmp (i+2) != yes || v.m.tmp i != 0 then midBad := midBad+1
          if v.m.bits i != child i then frame := frame+1
        if v.m.ids 0 != 1 then stack := stack+1
    let expected := match k with
      | 0 => (0,0,0,0,0)
      | 1 => (0,128,0,0,256)
      | 2 => (80,128,0,0,0)
      | 3 | 4 => (48,0,0,0,0)
      | 5 => (80,0,32,0,0)
      | _ => (0,0,0,64,0)
    unless (bad,midBad,frame,stack,extra) == expected do
      throw (IO.userError s!"unexpected control {k}")
    IO.println s!"{k} answers={bad} temp={midBad} frame={frame} stack={stack} outsideReads={extra}"
