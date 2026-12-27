import ATL.Complexity.MarkerSource

/-! Recognize both canonical unary headers and the whole serial syntax. Neither a malformed suffix nor a second tree passes. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}
open ATSPromise.Checked

def passed (w : Word) :=
  good w = true ∧ (players w).val = 1 ∧ good (Count.rest w) = true ∧
  validTree (atoms w).val (FlatSAT.payloadOf w)

theorem codeFields (f : F p) :
    let w := SerialHardness.code f
    good w = true ∧ (players w).val = 1 ∧ good (Count.rest w) = true ∧
    (atoms w).val = p ∧ FlatSAT.payloadOf w = putTree f.toInput [] := by
  have pos : 0 < p := FormulaInput.atoms_pos ⟨1,p,f.toInput⟩
  have a := header ⟨1,by decide⟩ (putHeader p (putTree f.toInput []))
  have b := header ⟨p,pos⟩ (putTree f.toInput [])
  dsimp only [SerialHardness.code,encodeFormula,putFormula,players,atoms,FlatSAT.payloadOf]
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem passed_iff (w : Word) : passed w ↔ Serial.Good w := by
  rw [Serial.good_iff]
  constructor
  · rintro ⟨a,e,b,h⟩
    obtain ⟨f,l,v⟩ := (valid _).mp h
    refine ⟨_,f,l,?_⟩
    have d := restore a
    rw [show (dim w).val = 1 from e] at d
    exact d.trans (congrArg (putHeader 1) ((restore b).trans (congrArg (putHeader (atoms w).val) v)))
  · rintro ⟨p,f,l,rfl⟩
    obtain ⟨a,b,c,d,e⟩ := codeFields f
    refine ⟨a,b,c,?_⟩
    rw [d,e]
    exact (valid _).mpr ⟨f,l,rfl⟩

theorem test (g : Emit C w) : Test C (fun i => passed (w i)) := by
  obtain ⟨a,k,t⟩ := dimension g
  obtain ⟨b,n,v⟩ := dimension t
  have hp := fun i => (atoms (w i)).property
  have u := constant C 1
  unfold passed validTree
  apply (Test.bit a).both
  apply (FlatSAT.numEq k u).both
  apply (Test.bit b).both
  apply (Syntax.tree u n hp v).both
  apply FlatSAT.everyTest u n hp v
  have j := FlatSAT.probes u n hp v
  exact (FlatSAT.boolTest j).either (((FlatSAT.tagTest j false true true).either
    (FlatSAT.tagTest j true false false)).both
      (Test.bit (ATSCell.bitRead (FlatSAT.tailRead j) (constant _ 0))).neg)

end ATL.Complexity.Marker
