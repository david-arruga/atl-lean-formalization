import ATL.Complexity.ATSReplayTape
import ATL.Complexity.ATSOracleBoundary

/-! A finite oracle configuration. The output stack has its newest bit on top.
The specification uses a function on all integer tape addresses and a buffer
in transmission order. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding

structure Frame (n a : Nat) where
  control : Fin n
  cells : Cells a
  back : Word

namespace Frame
variable {n a : Nat} (T : Table n a)

def initial (w : Word) : Frame n a := ⟨T.start,Cells.seed w,[]⟩

def move (y : Frame n a) (i : Instruction n a) (out : Option Bool) : Frame n a :=
  ⟨i.target,y.cells.shift i.write i.move,match out with
    | none => y.back
    | some b => b :: y.back⟩

def reply (y : Frame n a) (l r : Fin n) (b : Bool) : Frame n a :=
  ⟨if b then r else l,y.cells,[]⟩

structure Models (y : Frame n a) (x : State n a) : Prop where
  control : y.control = x.work.control
  cells : y.cells.Covers x.work
  buffer : y.back.reverse = x.buffer

theorem initial_models (w : Word) : (initial T w).Models (start T w) :=
  ⟨rfl,Cells.seed_covers T.start w,rfl⟩

variable {y : Frame n a} {x : State n a}

/-- One step, including the output bit, before any oracle interaction. -/
theorem step (h : Models y x) (live : T.answer y.control = none)
    {i : Instruction n a} {o : Option Bool}
    (cmd : T.instruction y.control y.cells.here = .ordinary i o) :
    ∃ x', issue T x = .step x' ∧ (y.move i o).Models x' := by
  rw [issue]
  rw [← h.control,live,← h.cells.atHead,cmd]
  refine ⟨_,rfl,rfl,Cells.shift_covers h.cells i,?_⟩
  cases o <;> simp [move,h.buffer]

/-- Either bit is permitted. Query submission clears the whole buffer. -/
theorem ask (h : Models y x) (live : T.answer y.control = none)
    {l r : Fin n} (cmd : T.instruction y.control y.cells.here = .ask l r) :
    ∃ f, issue T x = .query y.back.reverse f ∧ ∀ b, (y.reply l r b).Models (f b) := by
  rw [issue]
  rw [← h.control,live,← h.cells.atHead,cmd,h.buffer]
  refine ⟨_,rfl,fun _ => ⟨rfl,?_,rfl⟩⟩
  exact ⟨h.cells.atHead,h.cells.before,h.cells.after⟩

theorem finish (h : Models y x) {b : Bool} (e : T.answer y.control = some b) :
    issue T x = .halt b := by simp [issue,← h.control,e]

theorem move_back (y : Frame n a) (i : Instruction n a) (o : Option Bool) :
    (y.move i o).back.length ≤ y.back.length + 1 := by cases o <;> simp [move]

theorem move_space (y : Frame n a) (i : Instruction n a) (o : Option Bool) :
    (y.move i o).cells.width + (y.move i o).back.length ≤
      y.cells.width + y.back.length + 2 := by
  have t := y.move_back i o
  have b : (y.move i o).cells.width ≤ y.cells.width + 1 := Cells.shift_width ..
  omega

end Frame
end ATL.Complexity.ATSOracleTape
