import ATL.Complexity.TightPad

/-! Split the padded word just before the original positive-time
clause. The width-dependent marker atom is emitted twice. -/
namespace ATL.Complexity.TightTarget
open Encoding FixedMask HardDouble HardNames HardLogic FixedWire HardCompose
open HardDeadline HardDeadlineWord TightPad
variable {n a : Nat}

def language : Language := fun w => tightSAT w = true

def target (M : Machine n a) (k : Nat) (w : Word) :=
  let v := (names n a (span k w.length)).tag .center
  encodeFormula ⟨1,_,pad v (widen 1 (HardReduction.encode M w ((w.length+2)^k)))⟩

theorem correct (M : Machine n a) (k : Nat) (w : Word) :
    language (target M k w) ↔
      CTL.FiniteSatisfiable (HardReduction.encode M w ((w.length+2)^k)) := by
  simp only [language,target,tightSAT,onFormula_encode,InputFormula.checkTight_correct,tight]
  exact transfer (by decide : 0 < 1) _ (HardFragment.fragment ..)

def first (n a k : Nat) (w : Word) :=
  FixedHeader.bits 1 n a k w.length ++
    (TightPad.bits ((names n a (span k w.length)).tag .center) ++
      (lead ++ HardDeadline.bits n a k w ++ negBits))

def rows (M : Machine n a) (k : Nat) (w : Word) :=
  let d := span k w.length
  (first n a k w ++ FixedBlock.block 1 M k w) ++
    (tree (HardSeed.seed M (names n a d) d w) ++ negBits)

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    let d := span k w.length
    target M k w = rows M k w ++ wire 1 (HardGuard.rest M (names n a d) d) := by
  intro d
  have eq := FixedBlock.split 1 M k w
  rw [FixedBlock.header] at eq
  simp only [FixedBlock.word,FixedStart.initialWord,List.append_assoc] at eq
  have rest := List.append_cancel_left eq
  have head : target M k w = FixedHeader.bits 1 n a k w.length ++
      (TightPad.bits ((names n a d).tag .center) ++
        wire 1 (HardRules.formula M (names n a d) d w)) := by
    simp only [target,encodeFormula,putFormula,TightPad.split,FixedHeader.bits,
      ← putHeader_append,List.nil_append]
    rfl
  rw [head,rest]
  simp only [rows,first,d,List.append_assoc]

end ATL.Complexity.TightTarget
