import ATL.Complexity.SATSparseCarry

/-! The capacity comes from the actual compiler output. Outside the
scan interval the extra track can carry an arbitrary accumulator. -/
namespace ATL.Complexity.SATTableCounter
open Encoding SATCanvas SATMaskCounter SATMaskTrace SATReadRows TickPath DecisionLink

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "s" => output x

def dim := (SATRetain.representatives x).length
def frame (w : Word) (a : Ink) := board s (paint s (-2) (B+2) w a)
def start := board s SATLayout.clear

theorem initial : frame x (zero (dim x)) SATLayout.clear = start x := by
  rw [frame,dim,← SATSpan.capacity,clean]; rfl

theorem mask (w : Word) (a : Ink) (h : w.length = dim x) :
    readMask s (fun i => (TrackProduct.read 16 SATStamp.size (frame x w a i)).1)
      (-2) (B+2) = w := by
  simp only [frame,board,TrackProduct.tape,TrackProduct.unpack]
  exact SATCanvas.recover _ _ _ _ _ (by rw [SATSpan.capacity]; exact h)

theorem call (w : Word) (a : Ink) (h : w.length = dim x) :
    Call SATSparseCarry.machine (-3) (frame x w a) (2*B+7) (!(bump w).1)
      (-3) (frame x (bump w).2 a) := by
  have first : Path SATSparseCarry.machine ⟨0,-3,frame x w a⟩ 1 ⟨1,-2,frame x w a⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl rfl
  have mid := SATSparseCarry.sweep s (-2) (B+2) (SATSpan.span x) a w
    (by rw [SATSpan.capacity]; exact h)
  have last : Path SATSparseCarry.machine
      ⟨state (bump w).1,-3,frame x (bump w).2 a⟩ 1
      ⟨halt (bump w).1,-3,frame x (bump w).2 a⟩ :=
    InputCursor.unchanged (m := .stay) (by cases (bump w).1 <;> rfl) rfl
      (by cases (bump w).1 <;> simp [SATSparseCarry.machine,frame,board,TrackProduct.tape,
        TrackProduct.unpack,SATSpan.left,state,SATMaskCounter.halt])
  rw [show 2*B+7 = 1+(2*(B+2)+1)+1 by omega]
  exact ⟨_,join (join first mid) last,by cases (bump w).1 <;> rfl⟩

end ATL.Complexity.SATTableCounter
