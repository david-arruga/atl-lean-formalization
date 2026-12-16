import ATL.Complexity.ActiveInput
import ATL.Complexity.DenseAlphabet

/-! Indexed word-and-handle model. Each live transition has exactly
one class. Control includes finite dispatch, register tests at returns
and rebinding a bounded tuple of bank references. The initial binding
and final observation each incur one additional control charge. -/
namespace ATL.Complexity.IndexedCost

inductive Kind where
  | control | branch | arithmetic | multiply | read | write
  deriving DecidableEq

def instruction {α : Type} : WordISA.Ins α → Kind
  | .stop => .control
  | .jump .. | .lt .. => .branch
  | .calc _ .mul .. => .multiply
  | .calc .. => .arithmetic
  | .load .. => .read
  | .save .. => .write

def temporal (player : Bool) : TemporalCPU.State → Kind
  | .entry z | .copy z => instruction (TemporalPorts.code player z.pc)
  | .index _ (.active _ _ z) =>
    if IndexReturn.returned z.pc then .control else instruction (NextCode.code z.pc)
  | .index _ (.done _) => .control
  | .counter _ z => instruction (WorkCode.code player z.pc)

def job : (mode : StrategicJob.Mode) → StrategicJob.State mode → Kind
  | none => fun z => instruction (NextCode.code z.pc)
  | some player => temporal player

variable {k q p : Nat}

def writer : RowWriter.Reg q → Kind
  | .read _ _ _ _ z => instruction (GuardCode.code z.pc)
  | .width _ _ _ _ _ z => instruction (WidthCode.code z.pc)
  | .walk _ _ _ keep z => instruction (WalkCode.code keep z.pc)
  | .exit _ _ _ z => instruction (RowExit.code z.pc)
  | .load .. | .done .. => .control

def schedule : LabelSchedule.State k q → Kind
  | .atom _ _ z => instruction (LabelCode.code z.pc)
  | .base (.read _ z) => instruction (PrefixFetch.code z.pc)
  | .base (.writing _ _ _ z) => writer z
  | .base (.running _ _ mode z) => job mode z
  | .base (.point _ op z) => instruction (BooleanCode.code op z.pc)
  | .base (.fetch _) | .base (.done _) => .control

def indexed : ActiveMachine.State k q → Kind
  | .eval r => schedule r
  | .copy z => instruction (RootCopy.code z.pc)

def tree : LabelTree.State k q p → Kind
  | .building (.store _ _ _ z) => instruction (PrefixStore.code z.pc)
  | .building (.copy _ _ z) => instruction (MaskWords.code z.pc)
  | .evaluating _ (.preparing (.scan _ _ z)) => instruction (MenuCode.code z.pc)
  | .evaluating _ (.evaluating _ r) => schedule r
  | .evaluating _ (.projecting z) => instruction (RootCopy.code z.pc)
  | _ => .control

def dense : LabelBoot.State k q p → Kind
  | .converting (.row _ z) => instruction (LabelPackRow.code z.pc)
  | .converting _ => .control
  | .running _ r => tree r

end ATL.Complexity.IndexedCost
