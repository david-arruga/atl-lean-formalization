import ATL.Encoding.RelationVMCompile

namespace ATL.Encoding.Listed.Relation.VM
open Forward

/-- Reachable intermediate programs only. Arbitrary postfix programs
are outside this contract. The two tape runs are separated by generate. -/
theorem endpoint (K : Nat) (w : Word) (back : Bool) :
    ∃ t, t ≤ Validation.price K w.length ∧
      (∀ j, j < t → Validation.stopped (Validation.run j (Validation.start K w)) = false) ∧
      let x := Validation.run t (Validation.start K w)
      Validation.stopped x ∧
      ((x = .reject ∧ generate x back = none ∧ (limited K w back).1 = none) ∨
       ∃ u b n, generate x back = some u ∧ u.length ≤ budget (scale K w.length) ∧
         n ≤ 2*budget (scale K w.length) ∧
         (∀ j, Local.stopped prog (Local.after prog j (installed u)).phase = true ↔ n ≤ j) ∧
         (Local.after prog n (installed u)).tapes.bits = Physical.place [b] ∧
         (limited K w back).1 = some b) := by
  obtain ⟨t,a,h,l⟩ := Validation.first K w
  refine ⟨t,a,l,?_⟩
  rw [h]
  refine ⟨Validation.done ..,?_⟩
  have g := writer K w back
  have v := Validation.Consumer.agree K w back
  cases e : Validation.permitted K w with
  | none =>
    rw [e] at g
    exact .inl ⟨by rw [Validation.finish,e],g,(Validation.noAnswer ..).mp e⟩
  | some z =>
    rw [e] at g
    obtain ⟨rfl,hk,ok⟩ := (Validation.permitted_iff ..).mp e
    obtain ⟨timeBound,stop,output,_⟩ := evaluation z back K hk ok
    refine .inr ⟨code z back,decision z back,2*steps z back,g,?_,timeBound,stop,output,?_⟩
    · exact Nat.le_trans (sizes z back K hk).1 (sizes z back K hk).2
    rw [← v,Validation.finish,e]
    simp only [Validation.Consumer.observe,Validation.success,Validation.translated,
      Validation.Consumer.extract_eq,Validation.Consumer.onOutput]
    rfl

end ATL.Encoding.Listed.Relation.VM
