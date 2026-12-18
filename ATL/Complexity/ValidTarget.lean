import ATL.Complexity.ValidDecision

/-! Negate the canonical reduction word. All generated instances have
the requested signature, so no repair case occurs on this image. -/
namespace ATL.Complexity.ValidTarget
open Encoding FixedMask HardDouble HardNames HardLogic FixedWire HardCompose
open HardDeadline HardDeadlineWord ValidSyntax
variable {n a r : Nat}

def target (r : Nat) (M : Machine n a) (k : Nat) (w : Word) :=
  negateWord (FixedMask.target r M k w)

theorem negated (x : FormulaInput) (pos : 0 < x.players) :
    language x.players (encodeFormula x.neg) ↔ ¬ FixedDecision.language x.players (encodeFormula x) := by
  rw [language,fixedValid_iff,FixedDecision.language,fixedSAT,onFormula_encode,
    Bool.and_eq_true,decide_eq_true_eq,and_iff_right (Eq.refl x.players),FormulaInput.sat_iff]
  constructor
  · rintro ⟨y,e,_,_,valid⟩
    have same := congrArg decodeFormula e
    rw [decodeFormula_encode,decodeFormula_encode] at same
    cases Option.some.inj same
    rintro ⟨_,S,s,h⟩
    exact valid S s h
  · intro no
    exact ⟨x.neg,rfl,pos,rfl,fun S s h => no ⟨_,S,s,h⟩⟩

theorem correct (pos : 0 < r) (M : Machine n a) (k : Nat) (w : Word) :
    language r (target r M k w) ↔
      ¬ CTL.FiniteSatisfiable (HardReduction.encode M w ((w.length+2)^k)) := by
  rw [← FixedMask.correct pos M k w,target,FixedMask.target,negateWord_encode]
  exact negated _ pos

def first (r n a k : Nat) (w : Word) :=
  FixedHeader.bits r n a k w.length ++
    (negBits ++ (lead ++ HardDeadline.bits n a k w ++ negBits))

def rows (r : Nat) (M : Machine n a) (k : Nat) (w : Word) :=
  let d := span k w.length
  (first r n a k w ++ FixedBlock.block r M k w) ++
    (tree (HardSeed.seed M (names n a d) d w) ++ negBits)

theorem split (r : Nat) (M : Machine n a) (k : Nat) (w : Word) :
    let d := span k w.length
    target r M k w = rows r M k w ++ wire r (HardGuard.rest M (names n a d) d) := by
  intro d
  have eq := FixedBlock.split r M k w
  rw [FixedBlock.header] at eq
  simp only [FixedBlock.word,FixedStart.initialWord,List.append_assoc] at eq
  have rest := List.append_cancel_left eq
  have head : target r M k w = FixedHeader.bits r n a k w.length ++
      (negBits ++ wire r (HardRules.formula M (names n a d) d w)) := by
    rw [target,FixedMask.target,negateWord_encode,FixedHeader.bits,
      ← putHeader_append,← putHeader_append,List.nil_append]
    rfl
  rw [head,rest]
  simp only [rows,first,d,List.append_assoc]

end ATL.Complexity.ValidTarget
