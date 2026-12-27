import ATL.Complexity.ATSRoundWitnessProjection
import ATL.Complexity.ATSWitnessRun
import ATL.Complexity.ATSPairSATProjection
import ATL.Complexity.ATSReplayRawFast
import ATL.Complexity.ATSReplaySetupTransfer

/-! Exhaustive short-word checks and small unary powers. The cap in these
diagnostics is an observation point for the finite samples only. -/
namespace ATL.Complexity.ReplayChecks
open ATL ATL.Encoding ATL.Complexity ATL.Complexity.ATSOracleTape

private def all : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (all n).flatMap (fun x => [false::x,true::x])

private def witness (k : Nat) (q z : Word) : Bool :=
  let p := Witness.program k
  let y := p.runFrom (Witness.entry k q z) 400
  match Witness.parse k q z with
  | none => p.answer y.control == some false
  | some w => p.answer y.control == some true && y.stacks Witness.out == ATSVerifier.Family.pair q w

private def raw (d : Nat) (u : Word) : Bool :=
  let p := Raw.program d
  let y := p.run u 400
  match (decode (d+1) u).map Raw.project with
  | none => p.answer y.control == some false
  | some x => p.answer y.control == some true && y.stacks .word == x.word &&
    y.stacks .prior == x.prior && y.stacks .cert == x.cert &&
    y.stacks .fuel == List.replicate ((x.word.length+2)^d) true

private def setup (s k j : Nat) (u : Word) :=
  let p := Setup.program s k j
  let y := p.run u 400
  p.answer y.control == some true &&
    [Setup.Axis.word,.rounds,.witness,.horizon].all (fun a =>
       y.stacks (Setup.port a) == Setup.values u ((u.length+2)^s) ((u.length+2)^k) ((u.length+2)^j) a)

private def pairCheck (u : Word) := ATSPairSAT.program.observe u 120 == some (ATSPairSAT.check u)

private def M : Machine 4 0 where
  start := 0
  answer q := if q.val < 2 then none else some (q.val == 3)
  transition q s := match s with
    | .input b => ⟨if b then 1 else 0,s,.right⟩
    | _ => ⟨if q.val == 1 then 3 else 2,s,.stay⟩

private def round (k : Nat) (q z : Word) :=
  let y := (ATSRoundWitness.program M k).observe (ATSVerifier.Family.pair q z) 320
  let d := match readHeader q with
    | none => false
    | some (n,u) => n ≤ u.length && z.length == (n+2)^k && (q++z).getLast?.getD false
  y == some d

def pairs := (all 4).flatMap fun q => (all 4).map (fun z => (q,z))

def powers := (List.range 3).flatMap fun s => (List.range 3).flatMap fun k =>
  (List.range 3).flatMap fun j => (all 3).map (fun q => (s,k,j,q))

#guard (all 8).length == 511
#guard pairs.length == 961
#guard powers.length == 405
#guard (all 8).all (raw 0)
#guard (all 8).all (raw 1)
#guard (all 8).all pairCheck
#guard pairs.all (fun (q,z) => witness 0 q z)
#guard pairs.all (fun (q,z) => witness 1 q z)
#guard pairs.all (fun (q,z) => round 0 q z)
#guard pairs.all (fun (q,z) => round 1 q z)
#guard powers.all (fun (s,k,j,q) => setup s k j q)

end ATL.Complexity.ReplayChecks
