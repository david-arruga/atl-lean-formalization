import ATL.Complexity.ActiveRows
import ATL.Complexity.LabelSchedule

/-! No function-valued game, dense player matrix, nested label vector
or syntax tree is supplied to the indexed query controller. -/
namespace ATL.Complexity.ActiveSchedule
open SharedTable PrefixImage ActiveRows
open IndexMemory (Bank)
open LabelSchedule (State)

structure Input (k q p : Nat) where
  targets : Targets q
  directory : MenuCache.Cache
  labels : Bank
  code : Image
  endpoints : IndexKernel.Input

variable {k q p : Nat} (x : Input k q p)

def dispatch (z : RegionProgram.State) (op data : Nat) : State k q :=
  let a := fun i : Fin k => x.code.masks data i.val == 1
  let r := RowWriter.Reg.load (q := q) 0 q ⟨x.endpoints,x.directory.volume⟩ (fun _ => (0,0))
  match op with
  | 0 => .atom z data (LabelCode.start z x.labels)
  | 1 => .base (FetchControl.localCall z .neg WordRegion.zero)
  | 2 => .base (FetchControl.localCall z .disj WordRegion.zero)
  | 3 => .base (.writing z a none r)
  | 4 => .base (.writing z a (some true) r)
  | _ => .base (.writing z a (some false) r)

def tick : State k q → State k q
  | .atom z a r =>
    let g := LabelCode.cpu true q p a z
    if g.halt r then .base (.fetch (NextScheduler.resume z (BooleanReturn.output r)))
    else .atom z a (g.tick r)
  | .base (.fetch z) => .base (.read z (PrefixFetch.start x.code))
  | .base (.read z ⟨.ready,f,_⟩) => dispatch x z f.src f.dst
  | .base (.read z r) =>
    let g := PrefixFetch.cpu x.code z.row
    if g.halt r then .base (.done z) else .base (.read z (g.tick r))
  | .base r => .base (body x r)
where
  body (v : Input k q p) : FetchControl.State k q → FetchControl.State k q
    | .writing z a mode r =>
      match r with
      | .done n cur =>
        let y : EndpointWriter.Output := ⟨n,cur.mem⟩
        .running z y mode (StrategicJob.start z y mode)
      | _ => .writing z a mode (ActiveRows.tick v.targets v.directory.rows a z mode v.directory.volume r)
    | .running z y mode r =>
      let g := StrategicJob.cpu q v.directory.volume z y mode
      if g.halt r then .fetch (NextScheduler.resume z (StrategicJob.output q v.directory.volume z y mode r))
      else .running z y mode (g.tick r)
    | .point z kind r =>
      let g := BooleanCode.cpu (BooleanDispatch.args q z) kind
      if g.halt r then .fetch (NextScheduler.resume z (BooleanReturn.output r))
      else .point z kind (g.tick r)
    | .done z => .done z
    | r => r

end ATL.Complexity.ActiveSchedule
