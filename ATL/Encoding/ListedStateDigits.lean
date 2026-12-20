import ATL.Encoding.ListedScan

namespace ATL.Encoding.Listed.StateDigits

/-- Count paired digit tests up to and including the first mismatch. -/
def compareBits : Word → Word → Bool × Nat
  | [], [] => (true,0)
  | a :: as, b :: bs =>
    if a = b then
      let r := compareBits as bs
      (r.1,r.2+1)
    else (false,1)
  | _, _ => (false,0)

theorem comparison (a b : Word) :
    ((compareBits a b).1 = true ↔ a = b) ∧ (compareBits a b).2 ≤ a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareBits]
  | cons a as ih =>
    cases b with
    | nil => simp [compareBits]
    | cons b bs =>
      by_cases h : a = b
      · simp [compareBits,h,(ih bs).1,(ih bs).2]
      · simp [compareBits,h]

theorem diagonal (a : Word) : compareBits a a = (true,a.length) := by
  induction a <;> simp [compareBits, *]

theorem first_difference (s a b : Word) (u v : Bool) (h : u ≠ v) :
    compareBits (s ++ u :: a) (s ++ v :: b) = (false,s.length+1) := by
  induction s <;> simp [compareBits, *]

variable {q : Nat}

/-- Reserve both field constructions even when the first digit differs. -/
def compareState (u t : Fin q) : Bool × Nat :=
  let r := compareBits (putIndex u []) (putIndex t [])
  (r.1,2*indexWidth q + r.2)

theorem faithful (u t : Fin q) : (compareState u t).1 = decide (u = t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compareState,(comparison _ _).1,decide_eq_true_eq]
  constructor
  · intro h
    have e := congrArg (readIndex q) h
    simpa [readIndex_putIndex] using e
  · rintro rfl
    rfl

theorem cost (u t : Fin q) : (compareState u t).2 ≤ 3*indexWidth q := by
  have h := (comparison (putIndex u []) (putIndex t [])).2
  simp only [putIndex_length,List.length_nil,Nat.add_zero] at h
  simp only [compareState]
  omega

theorem match_cost (u : Fin q) : compareState u u = (true,3*indexWidth q) := by
  simp [compareState,diagonal,putIndex_length]
  omega

end ATL.Encoding.Listed.StateDigits
