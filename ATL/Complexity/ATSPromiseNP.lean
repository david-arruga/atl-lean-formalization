import ATL.Complexity.ATSPromiseVerify

/-! NP on the promised domain. The common total extension is
arbitrary off the promise. Hardness holds for every such extension. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSRetained ATSOnWords

noncomputable def mask (q : Query) := Classical.choose (decoded_spec q).2.2
noncomputable def target (q : Query) :=
  Classical.choose (Classical.choose_spec (decoded_spec q).2.2)

theorem shape (q : Query) : (decoded q).formula = .next (mask q) (.atom (target q)) :=
  Classical.choose_spec (Classical.choose_spec (decoded_spec q).2.2)

theorem checkedBit : Family.Bit inputs check := by
  have e (q : Query) : check q =
      (Listed.Certificate.check (View.rowAt (decoded q)) (fun j => (mask q)[j.val])
        (fun t => ((decoded q).rows t).labels[(target q).val]) q.guess).out := by
    have d := (Listed.Wire.decode_iff q.word (decoded q)).mpr (decoded_spec q).1.symm
    simp only [check,ATSPreWord.certificate,ATSDecode.parse_out,d,ATSPreWord.test,shape]
    rfl
  unfold Family.Bit Family.Emit
  simp only [e]
  exact view.verifier certificate shape

theorem predecessorComplete :
    ∃ K : Language, InNP K ∧ (∀ w, Promised w → (K w ↔ Pre w)) ∧
      ∀ L, InNP L → HardWriter.Reduces L K :=
  checked checkedBit

end ATL.Complexity.ATSPromise
