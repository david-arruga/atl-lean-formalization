import ATL.Encoding.ArrivalStackTape

/-! Synchronized two-phase control. A transition receives just the
finite control and the fifteen currently scanned symbols. -/
namespace ATL.Encoding.Listed.Forward.Physical
open Stack

def mapBank (f : α → β) (s : Bank α) : Bank β :=
  ⟨f s.menu,
   f s.left,
   f s.right,
   f s.width,
   f s.spent,
   f s.player,
   f s.usedPlayer,
   f s.action,
   f s.usedAction,
   f s.size,
   f s.pending,
   f s.bits,
   f s.dst,
   f s.hits,
   f s.out⟩

def zipBank (f : α → β → γ) (s : Bank α) (t : Bank β) : Bank γ :=
  ⟨f s.menu t.menu,
   f s.left t.left,
   f s.right t.right,
   f s.width t.width,
   f s.spent t.spent,
   f s.player t.player,
   f s.usedPlayer t.usedPlayer,
   f s.action t.action,
   f s.usedAction t.usedAction,
   f s.size t.size,
   f s.pending t.pending,
   f s.bits t.bits,
   f s.dst t.dst,
   f s.hits t.hits,
   f s.out t.out⟩

def readAll (s : Bank Tape) := mapBank scan s

theorem read_place (s : Bank Word) : readAll (mapBank place s) = Stack.top s := by
  simp only [readAll,mapBank,Physical.top,Stack.top]

theorem parallel (s : Bank Word) (cmd : Bank Op) :
    let a := mapBank place s
    let b := zipBank move a (zipBank beginOp cmd (readAll a))
    zipBank move b (zipBank endOp cmd (readAll b)) = mapBank place (applyOps s cmd) := by
  simp only [mapBank,zipBank,readAll,realize,applyOps]

inductive Phase where
  | fetch (cpu : CPU)
  | commit (next : CPU) (ops : Bank Op)
  deriving DecidableEq, Repr

structure System where
  phase : Phase
  tapes : Bank Tape

def transition : Phase → Bank Cell → Phase × Bank Command
  | .fetch cpu,h =>
    let action := rule cpu h
    (.commit action.1 action.2,zipBank beginOp action.2 h)
  | .commit target ops,h => (.fetch target,zipBank endOp ops h)

def halted : Phase → Bool
  | .fetch cpu => cpu.mode == .done
  | .commit .. => false

def pulse (m : System) : System :=
  if halted m.phase then m else
    let z := transition m.phase (readAll m.tapes)
    ⟨z.1,zipBank move m.tapes z.2⟩

def install (m : Config) : System := ⟨.fetch m.cpu,mapBank place m.store⟩

theorem double (m : Config) :
    pulse (pulse (install m)) = install (tick rule m) := by
  by_cases h : m.cpu.mode = .done
  · rw [Stack.stop m h]
    simp [pulse,install,halted,h]
  · have e := parallel m.store (rule m.cpu (Stack.top m.store)).2
    dsimp only at e
    rw [read_place] at e
    simp only [pulse,install,halted,beq_iff_eq,h,if_false,transition,read_place,
      Bool.false_eq_true,tick,e]

end ATL.Encoding.Listed.Forward.Physical
