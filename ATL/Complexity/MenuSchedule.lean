import ATL.Complexity.MenuReader

/-! A scheduler with raw directory handles. Agreement is pointwise
even on an arbitrary intermediate register file. -/
namespace ATL.Complexity.MenuSchedule
open Encoding SharedTable EndpointDirectory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (a : Fin k → Bool) (s : Fin q)
open StrategicJob
open IndexedScheduler (State)
open Instructions (Op)
variable (m : Nat) (u : IndexKernel.Input) (os : Array (Op k p))

def column : Op k p → IndexMemory.Bank
  | .atom a => fun j => if h : j < q then d.labels[j][a.val].toNat else 0
  | _ => WordRegion.zero

def dispatch (z : RegionProgram.State) (o : Op k p) : State k q :=
  match o with
  | .next c => .writing z c none (.load 0 q ⟨u,m⟩ (fun _ => (0,0)))
  | .always c => .writing z c (some true) (.load 0 q ⟨u,m⟩ (fun _ => (0,0)))
  | .until c => .writing z c (some false) (.load 0 q ⟨u,m⟩ (fun _ => (0,0)))
  | _ => .point z (BooleanDispatch.kind o) (BooleanReturn.start
      ⟨⟨column d o,WordRegion.zero⟩,WordRegion.blank,z.mem.ids,z.mem.bits,WordRegion.zero⟩)

def tick : State k q → State k q
  | .fetch z =>
    if h : z.row < os.size then dispatch d m u z os[z.row] else .done z
  | .writing z c mode r =>
    match r with
    | .done b cur =>
      let y : EndpointWriter.Output := ⟨b,cur.mem⟩
      .running z y mode (start z y mode)
    | _ => .writing z c mode (MenuReader.tick d t (SparseEval.read c) z mode m r)
  | .running z y mode r =>
    let g := cpu q m z y mode
    if g.halt r then .fetch (NextScheduler.resume z (output q m z y mode r))
    else .running z y mode (g.tick r)
  | .point z kind r =>
    let g := BooleanCode.cpu (BooleanDispatch.args q z) kind
    if g.halt r then .fetch (NextScheduler.resume z (BooleanReturn.output r))
    else .point z kind (g.tick r)
  | .done z => .done z

variable {v : Data q p} (h : MenuPorts.Matches d t v)
include h

theorem dispatch_eq (z : RegionProgram.State) (o : Op k p) :
    dispatch d m u z o = IndexedScheduler.dispatch v m u z o := by
  cases o <;> first | rfl | simp [dispatch,IndexedScheduler.dispatch,BooleanDispatch.memory,
    column,BooleanDispatch.column,h.1]

theorem same : tick d t m u os = IndexedScheduler.tick v m u os := by
  funext r
  cases r with
  | fetch z => simp only [tick,IndexedScheduler.tick,dispatch_eq d t m u h]
  | writing z c mode w =>
    simp only [tick,MenuReader.same d t (SparseEval.read c) z mode m h]
    cases w <;> rfl
  | _ => rfl

end ATL.Complexity.MenuSchedule
