import ATL.Complexity.ATSOracleTape

/-! MC-011 candidate. Replay a bounded machine until its next
oracle instruction or halt. Carry the remaining *physical* budget
through every resumption, including resumption by an incorrect
hypothetical answer. Timeout has a fixed negative reply. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue
variable {n a : Nat} (T : Table n a) (O : Word → Bool)

abbrev Cursor (n a : Nat) := State n a × Nat

def seek : Nat → State n a → Request (Cursor n a)
  | 0, x => .halt ((T.answer x.work.control).getD false)
  | i+1, x =>
    match issue T x with
    | .halt b => .halt b
    | .step y => seek i y
    | .query q f => .ask q (fun b => (f b,i))

def controller (budget : Nat → Nat) : Controller (Cursor n a) :=
  ⟨fun w => (start T w,budget w.length),fun c => seek T c.2 c.1⟩

theorem consumes (i : Nat) (x : State n a) {q f} (h : seek T i x = .ask q f)
    (b : Bool) : (f b).2 < i := by
  induction i generalizing x with
  | zero => rw [seek] at h; contradiction
  | succ i ih =>
    rw [seek] at h
    cases e : issue T x with
    | halt => rw [e] at h; contradiction
    | step y =>
      rw [e] at h
      exact Nat.lt_succ_of_lt (ih y h)
    | query u g =>
      rw [e] at h
      cases h
      exact Nat.lt_succ_self _

def outcome : Nat → State n a → Bool
  | 0, x => (T.answer x.work.control).getD false
  | t+1, x => outcome t (tick T O x)

theorem tail_run (w : Word) (t i : Nat) :
    outcome T O t (run T O w i) = (observe T O w (i+t)).getD false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [outcome,← run,ih,Nat.succ_add]
    rfl

theorem stop {x : State n a} {b : Bool} (h : issue T x = .halt b) :
    T.answer x.work.control = some b := by
  dsimp only [issue] at h
  split at h
  · cases h; assumption
  · split at h <;> contradiction

theorem stopped {x : State n a} {b : Bool} (h : issue T x = .halt b) (t : Nat) :
    outcome T O t x = b := by
  induction t with
  | zero => rw [outcome,stop T h]; rfl
  | succ t ih =>
    rw [outcome,tick,h]
    exact ih

/-- This predicate treats a request as the current observation.
An ordinary step before it consumes no dialogue position. -/
def reached (b : Bool) : Nat → Request (Cursor n a) → Prop
  | 0, r => r = .halt b
  | i+1, r => match r with
    | .halt _ => False
    | .ask q f => reached b i (seek T (f (O q)).2 (f (O q)).1)

theorem reaches (t : Nat) (x : State n a) :
    ∃ i ≤ t, reached T O (outcome T O t x) i (seek T t x) := by
  induction t generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ t ih =>
    rw [seek]
    cases e : issue T x with
    | halt b =>
      rw [stopped T O e]
      exact ⟨0,Nat.zero_le _,rfl⟩
    | step y =>
      rw [outcome,tick,e]
      obtain ⟨i,l,h⟩ := ih y
      exact ⟨i,Nat.le_succ_of_le l,h⟩
    | query q f =>
      rw [outcome,tick,e]
      obtain ⟨i,l,h⟩ := ih (f (O q))
      exact ⟨i+1,Nat.succ_le_succ l,h⟩

end ATL.Complexity.ATSOracleTape
