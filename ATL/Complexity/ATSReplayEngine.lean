import ATL.Complexity.ATSReplayBuffer

/-! A linear stack-step bound for the complete replay. Each queued bit
provides one unit of credit for its eventual pop. The bound is uniform
in the lengths and contents of the supplied history and certificate. -/
namespace ATL.Complexity.ATSOracleTape.Engine
open Encoding ATSStack
variable {n a : Nat} (T : Table n a)

def Reports (z : Word) (x : Store n a) : Result → Prop
  | .done b => x.control = .done b
  | .test q => x.control = .test ∧ x.stacks .query = q.map .input ∧ x.stacks .cert = z.map .input

theorem trace (t : Nat) (y : Frame n a) (prior z : Word) :
    ∃ x, (program T).Path (ready y t prior z) (2*t+y.back.length+1) x ∧
      Reports z x (Frame.drive T t y prior) := by
  induction t generalizing y prior with
  | zero =>
    exact ⟨_,(Program.Path.step (timeout T y prior z)).mono (by omega),rfl⟩
  | succ t ih =>
    rw [Frame.drive]
    cases e : T.answer y.control with
    | some b =>
      exact ⟨_,(Program.Path.step (halt T y (t+1) prior z e)).mono (by omega),rfl⟩
    | none =>
      cases c : T.instruction y.control y.cells.here with
      | ordinary i o =>
        obtain ⟨x,p,r⟩ := ih (y.move i o) prior
        have := y.move_back i o
        exact ⟨x,((Program.Path.step (ordinary T y t prior z e c)).trans p).mono (by omega),r⟩
      | ask l r =>
        cases prior with
        | nil =>
          exact ⟨_,(deliver T y t z e c).mono (by omega),rfl,rfl,rfl⟩
        | cons b bs =>
          obtain ⟨x,p,k⟩ := ih (y.reply l r b) bs
          exact ⟨x,((consume T y t b bs z e c).trans p).mono (by
            simp only [Frame.reply,List.length_nil]; omega),k⟩

theorem runs (w : Word) (t : Nat) (prior z : Word) :
    ∃ x, (program T).Path (loaded w t prior z) (2*t+2) x ∧
      Reports z x (Frame.drive T t (Frame.initial T w) prior) := by
  obtain ⟨x,p,e⟩ := trace T t (Frame.initial T w) prior z
  exact ⟨x,((Program.Path.step (boot T w t prior z)).trans p).mono (by
    simp only [Frame.initial,List.length_nil]; omega),e⟩

end ATL.Complexity.ATSOracleTape.Engine
