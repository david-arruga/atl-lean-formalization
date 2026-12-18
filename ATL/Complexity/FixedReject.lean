import ATL.Complexity.FixedGuard
import ATL.Complexity.SATFullDecision

/-! Reject incomplete and mismatched signatures before reading the tree. -/
namespace ATL.Complexity.FixedReject
open Encoding FixedGuard DecisionLink DecisionSeq InputCursor
variable {a : Nat} {s : Tape a} {i : Int} {w : Word}

def Matches (k : Nat) (w : Word) : Prop := ∃ rest, w = putHeader k rest

theorem failure (k : Nat) (h : At s i w) (bad : ¬ Matches k w) :
    ∃ t ≤ 2*k+1, ∃ j, Call (scan a k) i s t false j s := by
  induction k generalizing i w with
  | zero =>
    have e : (s i == .input false) = false := by
      cases w with
      | nil => rw [empty h]; rfl
      | cons b w =>
        cases b
        · exact (bad ⟨w,rfl⟩).elim
        · rw [head h]; rfl
    have read := test false i s
    rw [e] at read
    exact ⟨1,by omega,_,read⟩
  | succ k ih =>
    rw [scan]
    have read := test true i s
    cases e : (s i == .input true) with
    | false =>
      rw [e] at read
      exact ⟨1,by omega,_,fail _ read⟩
    | true =>
      rw [e] at read
      cases w with
      | nil => rw [empty h] at e; contradiction
      | cons b w =>
        rw [head h] at e
        cases b with
        | false => contradiction
        | true =>
          have rest : ¬ Matches k w := by
            rintro ⟨v,rfl⟩
            exact bad ⟨v,rfl⟩
          obtain ⟨t,le,j,run⟩ := ih (tail h) rest
          exact ⟨1+t,by omega,j,pass read (fail _ run)⟩

theorem header (x : FormulaInput) (k : Nat) :
    Matches k (encodeFormula x) ↔ x.players = k := by
  unfold Matches encodeFormula putFormula
  constructor
  · rintro ⟨rest,h⟩
    have e := congrArg readHeader h
    rw [readHeader_putHeader,readHeader_putHeader] at e
    exact congrArg Prod.fst (Option.some.inj e)
  · rintro rfl
    exact ⟨_,rfl⟩

theorem guard (k : Nat) (w : Word) :
    fixedSAT k w = true ↔ Matches k w ∧ SATInput.language w := by
  rw [fixedSAT_iff]
  constructor
  · rintro ⟨x,rfl,h,ok⟩
    exact ⟨(header x k).mpr h,x,rfl,ok⟩
  · rintro ⟨m,x,rfl,ok⟩
    exact ⟨x,rfl,(header x k).mp m,ok⟩

end ATL.Complexity.FixedReject
