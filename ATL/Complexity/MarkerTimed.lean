import ATL.Complexity.MarkerValidation

/-! The physical map emits a one-bit malformed word on rejection. This keeps even the empty input output nonempty for the compiler. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}
open ATSPromise.Checked

open Classical in
noncomputable def writer (w : Word) :=
  if passed w then lead ++ scan (atoms w).val (FlatSAT.payloadOf w) (chunk (atoms w).val)
  else [false]

theorem writes (g : Emit C w) : Emit C (fun i => writer (w i)) := by
  obtain ⟨_,n,v⟩ := dimension (dimension g).2.2
  have hp := fun i => (atoms (w i)).property
  have r := FlatSAT.probes (constant C 1) n hp v
  exact chooseWord (test g) (append (fixed C lead) (emit n hp v (P:=fun i => chunk (atoms (w i)).val)
    (chunkEmit (lift (size v) n) (fun u => hp u.1) r))) (fixed C _)

theorem exactCode (f : F p) (h : Small f) : writer (SerialHardness.code f) = out f := by
  have g : passed (SerialHardness.code f) := (passed_iff _).mpr (Serial.good_iff.mpr ⟨p,f,h,rfl⟩)
  obtain ⟨_,_,_,a,b⟩ := codeFields f
  rw [writer,if_pos g,a,b,scan_eq,printTree f h,prefixBits]

theorem reject {u : Word} (h : ¬Serial.Good u) : writer u = [false] := by
  rw [writer,if_neg (fun b => h ((passed_iff _).mp b))]

theorem timed : HardWriter.Timed writer := by
  have g : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp (writes g))
  have h : ¬passed [] := fun a => Bool.false_ne_true a.1
  change writer [] ≠ []
  rw [writer,if_neg h]
  decide

theorem correctness (w : Word) : one (writer w) ↔ SerialHardness.language w := by
  by_cases a : Serial.Good w
  · obtain ⟨p,f,h,rfl⟩ := Serial.good_iff.mp a
    rw [exactCode f h,SerialHardness.canonical f h]
    exact onCode f h
  · rw [reject a]
    refine iff_of_false ?_ (fun ⟨_,f,h,b,_⟩ => a (Serial.good_iff.mpr ⟨_,f,h,b⟩))
    rintro ⟨f,_,e,_⟩
    have u := congrArg List.length e
    rw [SerialHardness.code,encodeFormula_length] at u
    simp at u; omega

theorem reduction : HardWriter.Reduces SerialHardness.language one :=
  ⟨writer,timed,correctness⟩

end ATL.Complexity.Marker
