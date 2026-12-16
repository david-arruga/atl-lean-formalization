import ATL.Complexity.TemporalDispatch

/-! A common subroutine interface for all three strategic operators.
The mode selects a finite control type and fixes the guard policy. -/
namespace ATL.Complexity.StrategicJob
open Encoding WordPath
open Instructions (Op)
abbrev Mode := Option Bool

def State : Mode → Type
  | none => NextCode.Config
  | some _ => TemporalCPU.State

def op {k p : Nat} (c : Vector Bool k) : Mode → Op k p
  | none => .next c
  | some b => TemporalDispatch.op b c

variable (q m : Nat) (s : RegionProgram.State) (z : EndpointWriter.Output)

def guard : Mode → Fin q → Bool
  | none => fun _ => true
  | some b => TemporalDispatch.guard s b

def cpu : (mode : Mode) → Machine (State mode)
  | none => NextCode.cpu (NextInterface.args q m z s)
  | some b => TemporalDispatch.cpu q m s b z

def start : (mode : Mode) → State mode
  | none => NextScheduler.launch s z
  | some _ => TemporalDispatch.start s z

def output : (mode : Mode) → State mode → RegionBank.Mem
  | none => fun v => NextResult.stack (NextInterface.args q m z s) v.m
  | some b => TemporalDispatch.result q m s b z

def limit (N : Nat) : Mode → Nat
  | none => NextInterface.limit q m N
  | some _ => TemporalInterface.limit q m N

theorem fits (k N : Nat) (mode : Mode) :
    limit q m N mode ≤ NextScheduler.bound k q m N := by
  cases mode <;> simp only [limit,NextInterface.limit,TemporalInterface.limit,NextScheduler.bound] <;> omega

end ATL.Complexity.StrategicJob
