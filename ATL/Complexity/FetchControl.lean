import ATL.Complexity.PrefixFetch

/-! The writer receives a view of one mask row. The instruction
stream and its vector-valued constructors occur only in the proof. -/
namespace ATL.Complexity.FetchControl
open Encoding PrefixImage SharedTable WordPath
open StrategicJob (Mode)
open Instructions (Op)
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image)

inductive State (k q : Nat) where
  | fetch (z : RegionProgram.State)
  | read (z : RegionProgram.State) (r : WordISA.State PrefixFetch.PC)
  | writing (z : RegionProgram.State) (a : Fin k → Bool) (mode : Mode) (r : RowWriter.Reg q)
  | running (z : RegionProgram.State) (y : EndpointWriter.Output) (mode : Mode)
      (r : StrategicJob.State mode)
  | point (z : RegionProgram.State) (kind : BooleanCode.Kind) (r : WordISA.State BooleanCode.PC)
  | done (z : RegionProgram.State)

def encode : IndexedScheduler.State k q → State k q
  | .fetch z => .fetch z
  | .writing z c mode r => .writing z (SparseEval.read c) mode r
  | .running z y mode r => .running z y mode r
  | .point z kind r => .point z kind r
  | .done z => .done z

def column (a : Nat) : IndexMemory.Bank := fun i =>
  if h : i < q then if e : a < p then d.labels[i][a].toNat else 0 else 0

def localCall (z : RegionProgram.State) (kind : BooleanCode.Kind)
    (col : IndexMemory.Bank) : State k q :=
  .point z kind (BooleanReturn.start
    ⟨⟨col,WordRegion.zero⟩,WordRegion.blank,z.mem.ids,z.mem.bits,WordRegion.zero⟩)

def dispatch (z : RegionProgram.State) (op data : Nat) : State k q :=
  let a := fun i : Fin k => b.masks data i.val == 1
  let r := RowWriter.Reg.load (q := q) 0 q ⟨u,m⟩ (fun _ => (0,0))
  match op with
  | 0 => localCall z .atom (column d data)
  | 1 => localCall z .neg WordRegion.zero
  | 2 => localCall z .disj WordRegion.zero
  | 3 => .writing z a none r
  | 4 => .writing z a (some true) r
  | _ => .writing z a (some false) r

theorem decoded (z : RegionProgram.State) (j : Nat) (o : Op k p) (h : Cell b j o) :
    dispatch d m u b z (b.tags j) (b.data j) = encode (MenuSchedule.dispatch d m u z o) := by
  rw [h.1,h.2.1]
  cases o with
  | atom a =>
    have e : column d a.val = MenuSchedule.column d (Op.atom (k := k) a) := by
      funext i; simp [column,MenuSchedule.column,a.isLt]
    simp only [dispatch,tag,payload,e]
    rfl
  | neg | disj => rfl
  | «next» c | always c | «until» c =>
    simp only [dispatch,tag,payload,PrefixImage.bind h c rfl]
    rfl

end ATL.Complexity.FetchControl
