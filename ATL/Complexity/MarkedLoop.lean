import ATL.Complexity.IndexedCall

/-! A body returns to its own instruction address, possibly changing
the stack. Transfer ticks and the final failed search are charged. -/
namespace ATL.Complexity.MarkedLoop
open DecisionLink DecisionSeq RemainingMarks ReverseRoute

variable {n : Nat} (M : Machine n 21)

abbrev cycle := DecisionCycle.loop M prev
abbrev driver := follow prev (cycle M)

inductive Actions : Tape 21 → List Nat → Nat → Tape 21 → Prop
  | nil (s) : Actions s [] 0 s
  | cons {s v w : Tape 21} {j : Nat} {js : List Nat} {t u : Nat}
      (body : Call M j s t true j v) (keep : ∀ k : Int, -3 ≤ k → k < j → v k = s k)
      (rest : Actions v js u w) : Actions s (j :: js) (t+u) w

variable {M} {s v w : Tape 21} {i j : Nat} {js : List Nat} {t u : Nat}

theorem iterate (p : Call M i s t true i v) (h : Pending v i js)
    (a : Actions M v js u w) :
    Call (cycle M) i s (t+u+i+5+3*js.length) true (-3) w := by
  induction a generalizing i s t with
  | nil =>
    rw [List.length_nil,show t+0+i+5+3*0 = t+1+(i+4) by omega]
    exact DecisionCycle.done p (done h)
  | @cons v y z j js r l body keep _ ih =>
    obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
    have q := ih body (frame next keep)
    rw [List.length_cons,show t+(r+l)+i+5+3*(js.length+1) =
        t+1+(i-j+1)+1+(r+l+j+5+3*js.length) by omega]
    exact DecisionCycle.again p hit q

theorem execute (h : Pending s i (j :: js)) (a : Actions M s (j :: js) t w) :
    Call (driver M) i s (t+i+3+3*(j :: js).length) true (-3) w := by
  obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
  cases a with
  | @cons _ y _ _ _ r l body keep rest =>
    rw [List.length_cons,show r+l+i+3+3*(js.length+1) =
      i-j+1+(r+l+j+5+3*js.length) by omega]
    exact pass hit (iterate body (frame next keep) rest)

end ATL.Complexity.MarkedLoop
