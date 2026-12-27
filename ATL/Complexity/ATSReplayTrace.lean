import ATL.Complexity.ATSReplayFrame

/-! Running up to the current request with a single decreasing clock.
Earlier replies are popped from a finite list, never checked for truth.
On exhausting the clock the current answer is still visible. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue

inductive Result where
  | done (b : Bool)
  | test (q : Word)
  deriving DecidableEq

namespace Frame
variable {n a : Nat} (T : Table n a)

def drive : Nat → Frame n a → Word → Result
  | 0,y,_ => .done ((T.answer y.control).getD false)
  | t+1,y,prior =>
    match T.answer y.control with
    | some b => .done b
    | none =>
      match T.instruction y.control y.cells.here with
      | .ordinary i o => drive t (y.move i o) prior
      | .ask l r =>
        match prior with
        | [] => .test y.back.reverse
        | b :: bs => drive t (y.reply l r b) bs

/-- The list of answers acts on the current request. Once halted,
the controller ignores any unused suffix. -/
def follow : Word → Request (Cursor n a) → Result
  | _,.halt b => .done b
  | [],.ask q _ => .test q
  | b :: bs,.ask _ f => follow bs (seek T (f b).2 (f b).1)

theorem drive_eq (t : Nat) (y : Frame n a) (x : State n a) (prior : Word)
    (h : y.Models x) : drive T t y prior = follow T prior (seek T t x) := by
  induction t generalizing y x prior with
  | zero => rw [drive,seek,follow,h.control]
  | succ t ih =>
    rw [drive,seek]
    cases e : T.answer y.control with
    | some b => rw [finish T h e,follow]
    | none =>
      cases c : T.instruction y.control y.cells.here with
      | ordinary i o =>
        obtain ⟨x',r,s⟩ := step T h e c
        rw [r]
        exact ih _ _ _ s
      | ask l r =>
        obtain ⟨f,u,v⟩ := ask T h e c
        rw [u]
        cases prior with
        | nil => rw [follow]
        | cons b bs =>
          rw [follow]
          exact ih _ _ _ (v b)

theorem query_size {t : Nat} {y : Frame n a} {prior q : Word}
    (h : drive T t y prior = .test q) : q.length ≤ y.back.length + t := by
  induction t generalizing y prior with
  | zero => rw [drive] at h; contradiction
  | succ t ih =>
    rw [drive] at h
    split at h
    · contradiction
    · split at h
      · rename_i i o _
        have := ih h
        have := y.move_back i o
        omega
      · split at h
        · cases h; simp
        · have u := ih h
          simp only [reply,List.length_nil,Nat.zero_add] at u
          omega

end Frame
end ATL.Complexity.ATSOracleTape
