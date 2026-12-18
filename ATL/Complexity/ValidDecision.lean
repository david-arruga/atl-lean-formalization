import ATL.Complexity.ValidClock

/-! A total decider for finite validity, including both header failures. -/
namespace ATL.Complexity.ValidDecision
open Encoding FixedGuard FixedReject ValidSyntax ValidTag ValidClock
open DecisionLink DecisionSeq InputCursor

def body := follow (ValidTag.machine _) ValidUnsat.decider
def machine (r : Nat) := follow (scan _ r) body

theorem mismatch {r : Nat} {w : Word} (bad : ¬ Matches r w) :
    false = true ↔ language r w := by
  rw [language,fixedValid_iff]
  constructor
  · intro h; cases h
  · rintro ⟨x,rfl,_,eq,_⟩
    exact (bad ((header x r).mpr eq)).elim

theorem missing {r : Nat} {w : Word} (bad : readHeader w = none) :
    false = true ↔ language r (putHeader r w) := by
  rw [language,fixedValid_iff]
  constructor
  · intro h; cases h
  · rintro ⟨x,eq,_,_,_⟩
    have q := congrArg readHeader eq
    simp only [encodeFormula,putFormula,readHeader_putHeader,Option.some.injEq,Prod.mk.injEq] at q
    rw [q.2,readHeader_putHeader] at bad
    cases bad

theorem decision (r : Nat) : (machine r).DecidesWithin (language r) (cost r) := by
  intro w
  unfold machine cost
  by_cases m : Matches r w
  · obtain ⟨v,rfl⟩ := m
    have read := success r (start SATLayerResult.W (putHeader r v))
    cases e : readHeader v with
    | none =>
      have q := fail ValidUnsat.decider (absent SATLayerResult.W r v e)
      exact ⟨_,Nat.add_le_add_left (Nat.le_trans (by omega) (Nat.le_add_right ..)) _,false,(initial (pass read q)).1,missing e⟩
    | some pair =>
      rcases pair with ⟨p,u⟩
      obtain rfl := (readHeader_iff ..).mp e
      obtain ⟨t,le,b,h,ok⟩ := ValidUnsat.exponential (field r p (HardDeadline.negBits ++ u))
      have q := pass (ValidTag.run SATLayerResult.W r p u) (FixedDecision.call h)
      have len : (field r p (HardDeadline.negBits ++ u)).length =
          (field r p u).length+3 := by
        simp only [field,HardDeadline.negBits,putHeader_length,List.length_append,
          List.length_cons,List.length_nil]
        omega
      rw [len] at le
      exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left le _) _,b,
        (initial (pass read q)).1,ok.trans (transfer r p u)⟩
  · obtain ⟨t,le,j,run⟩ := failure r (start SATLayerResult.W w) m
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,(initial (fail body run)).1,mismatch m⟩

theorem membership (r : Nat) : InEXPTIME (language r) :=
  InEXPTIME.of_bound ⟨_,_,machine r,decision r⟩ (2*r+3300) 2 (bound r)

end ATL.Complexity.ValidDecision
