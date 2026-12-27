import ATL.Complexity.MarkerHeader

/-! Total failure bound for truncated or mismatched headers. Rejection needs no rewind. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open DecisionLink DecisionSeq InputCursor FixedGuard
variable {a : Nat} {s : Tape a} {i : Int} {w : Word}

theorem failureBoth (k : Nat) (h : At s i w) (bad : ¬ matchesBoth k w) :
    ∃ t ≤ 2*(k+2)+1, ∃ j, Call (check a k) i s t false j s := by
  induction k generalizing i w with
  | zero =>
    rw [check]
    have e := read i s
    cases b : (s i == .input false) with
    | false =>
      rw [b] at e
      exact ⟨1,by omega,_,fail _ e⟩
    | true =>
      rw [b] at e
      cases w with
      | nil => rw [empty h] at b; contradiction
      | cons c w =>
        rw [head h] at b
        cases c with
        | true => contradiction
        | false =>
          have l : ¬ FixedReject.Matches 1 w := by
            rintro ⟨v,rfl⟩
            exact bad ⟨v,rfl⟩
          obtain ⟨t,d,j,r⟩ := FixedReject.failure 1 (tail h) l
          exact ⟨1+t,by omega,j,pass e (fail _ r)⟩
  | succ k ih =>
    rw [check]
    have e := FixedGuard.test true i s
    cases b : (s i == .input true) with
    | false =>
      rw [b] at e
      exact ⟨1,by omega,_,fail _ e⟩
    | true =>
      rw [b] at e
      cases w with
      | nil => rw [empty h] at b; contradiction
      | cons c w =>
        rw [head h] at b
        cases c with
        | false => contradiction
        | true =>
          have l : ¬ matchesBoth k w := by
            rintro ⟨v,rfl⟩
            exact bad ⟨v,rfl⟩
          obtain ⟨t,d,j,r⟩ := ih (tail h) l
          exact ⟨1+t,by omega,j,pass e (fail _ r)⟩

end Single

end ATL.Complexity.Marker
