import ATL.Complexity.SerialWriter

/-! SAT-025 diagnostics for the actual first-halt statements. -/
namespace ATL.Complexity.Serial.Tests
open Encoding SerialMaps HardLogic

theorem rejects {w : Word} (h : ¬ Good w) (k : Nat) :
    let M := compiler (program (writeWide k))
    ∃ t, M.FirstHalt w t ∧ M.space w t ≤ 3*(w.length+2).log2 ∧ M.output w t = [] := by
  obtain ⟨t,a,b,c⟩ := space_bound (wide_prints k) w
  exact ⟨t,a,b,c.trans (invalid _ h)⟩

/-- 11 is unused in the two-bit encoding of three atoms. -/
theorem unused :
    ¬ Good (putHeader 1 (putHeader 3 [false,false,false,true,true])) := by
  rintro ⟨n,u,h,f⟩
  have e : putHeader 2 [false,false,false,true,true] = putHeader n u := by
    exact List.cons.inj (List.cons.inj (List.cons.inj h).2).2 |>.2
  have q := congrArg readHeader e
  rw [readHeader_putHeader,readHeader_putHeader] at q
  cases q
  obtain ⟨_,_,a,_⟩ := peel f
  have bad : token 3 [false,false,false,true,true] = none := by decide +kernel
  rw [bad] at a
  contradiction

def mixed : F 3 := .disj (.neg (.always .all (.atom 2))) (.next .all (.atom 0))

theorem marker :
    let w := SerialHardness.code mixed
    let M := compiler (program writeTight)
    ∃ t, M.FirstHalt w t ∧ M.output w t =
      encodeFormula ⟨1,3,TightPad.pad 2 mixed.toInput⟩ ∧
      (M.output w t).length = w.length + 30 := by
  have small : HardFragment.Small mixed := by simp [mixed,HardFragment.Small]
  obtain ⟨t,h,_,o⟩ := space_bound tight_prints (SerialHardness.code mixed)
  rw [canonical_map padded mixed small] at o
  refine ⟨t,h,?_,?_⟩
  · rw [o,padded,FixedMask.one mixed small]; rfl
  · rw [o,pad_overhead mixed small]; rfl

theorem allFour (k : Nat) (pos : 0 < k) :
    HardWriter.Reduces SerialHardness.language (FixedDecision.language k) ∧
    HardWriter.Reduces SerialHardness.language SATInput.language ∧
    HardWriter.Reduces SerialHardness.language TightTarget.language ∧
    HardWriter.Reduces SerialHardness.language GeneralHard.language :=
  ⟨fixed_reduction pos,supplied_reduction,tight_reduction,general_reduction⟩

#print axioms rejects
#print axioms unused
#print axioms marker
#print axioms allFour
end ATL.Complexity.Serial.Tests
