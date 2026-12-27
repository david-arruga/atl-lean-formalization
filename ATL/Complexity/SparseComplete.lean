import ATL.Complexity.SparseOutput

/-! On every input the hardness transducer emits a sparse formula.
The sole occurring name is zero, even on a negative instance. -/
namespace ATL.Complexity.Sparse
open Encoding SingleArena Block.Paper
variable {k : Nat}

theorem singleRun (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a, ∃ T : Transducer n a, ∃ j : Nat, ∀ w,
      ∃ t ≤ (w.length+2)^j, T.FirstHalt w t ∧
        ∃ g : Expr (Fin k) Nat, T.output w t = inputWord g ∧
          (∀ i, uses i g ↔ i = 0) ∧ (∀ i, ¬ SingleLiteral.mentions g i) ∧
          (Satisfiable pos g ↔ L w) ∧ ∀ s, single s pos (T.output w t) ↔ L w := by
  obtain ⟨n,a,T,j,run⟩ := SingleLiteral.singleRun pos h
  let f := fun w => T.output w (Classical.choose (run w))
  have timed : HardWriter.Timed f :=
    ⟨n,a,T,j,fun w => ⟨_,(run w).choose_spec.1,(run w).choose_spec.2.1,rfl⟩⟩
  obtain ⟨r,b,U,d,time⟩ := printAfter timed
  refine ⟨r,b,U,d,fun w => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time w
  obtain ⟨x,e,occ,empty,sat,_⟩ := (run w).choose_spec.2.2
  have eq : U.output w t = inputWord (firstName x) :=
    out.trans ((congrArg printOne e).trans (printedWord pos x))
  refine ⟨t,le,stop,_,eq,fun i => ?_,?_,sat,fun s => ?_⟩
  · rw [unchanged,and_iff_left occ]
  · rw [firstName,mentions]
    exact empty
  · rw [eq,oneTree s pos occ]
    exact sat

theorem singleHard (s : Bool) (pos : 0 < k) : HardWriter.Hard (single s pos) := by
  intro L h
  obtain ⟨n,a,T,d,run⟩ := singleRun pos h
  refine ⟨fun w => T.output w (Classical.choose (run w)),
    ⟨n,a,T,d,fun w => ⟨_,(run w).choose_spec.1,(run w).choose_spec.2.1,rfl⟩⟩,fun w => ?_⟩
  obtain ⟨_,_,_,_,_,ok⟩ := (run w).choose_spec.2.2
  exact ok s

theorem singleComplete (s : Bool) (pos : 0 < k) :
    InEXPTIME (single s pos) ∧ HardWriter.Hard (single s pos) :=
  ⟨singleUpper s pos,singleHard s pos⟩

theorem fullHard (pos : 0 < k) : HardWriter.Hard (language pos) := by
  intro L h
  obtain ⟨n,a,T,d,run⟩ := singleRun pos h
  refine ⟨fun w => T.output w (Classical.choose (run w)),
    ⟨n,a,T,d,fun w => ⟨_,(run w).choose_spec.1,(run w).choose_spec.2.1,rfl⟩⟩,fun w => ?_⟩
  obtain ⟨g,e,_,_,sat,_⟩ := (run w).choose_spec.2.2
  change language pos (T.output w (run w).choose) ↔ L w
  rw [e,onInput]
  exact sat

theorem fullComplete (pos : 0 < k) :
    InEXPTIME (language pos) ∧ HardWriter.Hard (language pos) :=
  ⟨membership pos,fullHard pos⟩

end ATL.Complexity.Sparse
