import ATL.Complexity.LiteralImage

/-! RS19 Theorems 5.2 and 5.6 on the literal grammar. The final
transducer emits the whole implication and falsity syntax. There is
no subsequent untimed decoding or Boolean expansion in the reduction. -/
namespace ATL.Complexity.SingleLiteral
open Encoding Block.Paper BlockWriter.Primitive SingleArena
variable {k p : Nat}

theorem complete (strict : Bool) (pos : 0 < k) :
    InEXPTIME (language strict pos) ∧ HardWriter.Hard (language strict pos) :=
  ⟨membership strict pos,fun L h =>
    LiteralMachine.lift strict pos ((Marker.Single.complete pos).2 L h)⟩

/-- A no-instance also decodes to a legal formula, and the same
sole variable occurs in the output on every word. -/
theorem singleRun (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a, ∃ T : Transducer n a, ∃ j : Nat, ∀ w,
      ∃ t ≤ (w.length+2)^j, T.FirstHalt w t ∧
        ∃ g : Expr (Fin k) (Fin 1), T.output w t = inputWord g ∧
          ¬ closed g ∧ (∀ i, ¬ mentions g i) ∧
          (printed pos g ↔ L w) ∧ ∀ strict, language strict pos (T.output w t) ↔ L w := by
  obtain ⟨n,a,T,j,run⟩ := SingleLanguage.decoded pos h
  let f := fun w => T.output w (Classical.choose (run w))
  have timed : HardWriter.Timed f :=
    ⟨n,a,T,j,fun w => ⟨_,(run w).choose_spec.1,(run w).choose_spec.2.1,rfl⟩⟩
  obtain ⟨r,b,U,d,time⟩ := LiteralMachine.after timed
  refine ⟨r,b,U,d,fun w => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time w
  obtain ⟨x,e,_,empty,sat⟩ := (run w).choose_spec.2.2
  have eq : U.output w t = inputWord (raise x.decode) := by
    exact out.trans ((congrArg LiteralMachine.writer e).trans (LiteralMachine.exact x pos))
  refine ⟨t,le,stop,_,eq,occurs _,fun i u => empty i ((raised _ _).mp u),sat,fun strict => ?_⟩
  rw [eq,onTree,and_iff_right (fun _ => occurs x.decode)]
  exact sat

def source (pos : 0 < k) (w : Word) : Prop :=
  ∃ b, ∃ f : Expr (Fin k) (Fin b), w = inputWord f ∧ printed pos f

noncomputable def translate (w : Word) := LiteralMachine.writer (total w)

theorem translate_timed : HardWriter.Timed translate :=
  LiteralMachine.after totalTimed

theorem translate_tree (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    translate (inputWord f) = inputWord (image f) := by
  rw [translate,total_eq pos,outputWord,LiteralMachine.exact _ pos]
  rfl

theorem allWords (strict : Bool) (pos : 0 < k) (w : Word) :
    language strict pos (translate w) ↔ source pos w := by
  rw [translate,LiteralMachine.correct strict pos,total_iff pos]
  simp only [source,sourceLanguage,printed_iff]

theorem reduction (strict : Bool) (pos : 0 < k) :
    HardWriter.Reduces (source pos) (language strict pos) :=
  ⟨_,translate_timed,allWords strict pos⟩

/-- The same finite table handles arbitrary positive signatures, all
coalitions and the empty propositional alphabet. -/
theorem embedding :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat,
      ∀ {r b : Nat} (pos : 0 < r) (f : Expr (Fin r) (Fin b)),
        ∃ t ≤ ((inputWord f).length+2)^d, T.FirstHalt (inputWord f) t ∧
          T.output (inputWord f) t = inputWord (image f) ∧
          ¬ closed (image f) ∧ mentions (image f) = mentions f ∧
          (printed pos (image f) ↔ printed pos f) := by
  obtain ⟨n,a,T,d,time⟩ := translate_timed
  refine ⟨n,a,T,d,fun pos f => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time (inputWord f)
  exact ⟨t,le,stop,out.trans (translate_tree pos f),occurs _,support f,image_sat pos f⟩

end ATL.Complexity.SingleLiteral
