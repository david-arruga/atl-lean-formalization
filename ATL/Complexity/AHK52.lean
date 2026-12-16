import ATL.Complexity.FormulaLength
import ATL.Complexity.FiniteInstruction
import ATL.Complexity.ExplicitComplete

/-! Alur, Henzinger and Kupferman (2002), Theorem 5.2.
The linear product theorem is for explicitly indexed games with
word and handle operations. P-completeness uses binary encodings
and deterministic logarithmic-space many-one reductions. -/
namespace ATL.Complexity.AHK52
open Encoding IndexedMeter ActiveSchedule
open IndexMemory (Bank)
open PrefixImage (Image)

/-- The executable algorithm is ActiveAnswer.evaluate. Its charged
specification includes a first halt and simultaneous output for all
states. The same constant works for every valid indexed presentation. -/
def LinearTime (prices : Prices) :=
  ∃ C : Nat, 0 < C ∧ ∀ (x : GameInput) (f : InputFormula x.players.val x.atoms.val),
    (∃ d, ActiveInput.Represents x f d) ∧
    ∀ d, ActiveInput.Represents x f d →
      ActiveSize.gameWords d ≤ 6*x.game.transitionCount+x.states.val*x.atoms.val ∧
      ∀ (i j o : Bank),
        ModelChecking.Indexed x f prices d i j o (C*x.game.transitionCount*f.decode.nodeCount) ∧
        ∀ s : Fin x.states.val,
          (ActiveAnswer.evaluate d i j o).map (fun w => w s.val) = some 1 ↔
            x.game.toModel.Satisfies f.decode s

theorem modelChecking_linear (prices : Prices) : LinearTime prices := by
  obtain ⟨c,pos,h⟩ := ModelChecking.linear prices
  refine ⟨c,pos,?_⟩
  intro x f
  let z : Bank := fun _ => 0
  obtain ⟨d,r,_⟩ := ActiveInput.existsInput x f (fun _ => ⟨0,z,z⟩) z
    ⟨0,z,z,fun _ => z⟩ ⟨z,z⟩
  exact ⟨⟨d,r⟩,fun data ok => ⟨ActiveInput.size ok,fun i j o =>
    ⟨h x f data ok i j o,ModelChecking.executable x f data ok i j o⟩⟩⟩

/-- Independent dense-input witness covering conversion, menu scanning,
tree compilation, evaluation and output with bounded signatures. -/
theorem dense (prices : Prices) (k p : Nat) :
    ∃ C : Nat, 0 < C ∧ ∀ (x : GameInput) (f : InputFormula x.players.val x.atoms.val),
      x.players.val ≤ k → x.atoms.val ≤ p →
      ∀ (t : MenuBanks.Table) (b : Image) (a : IndexKernel.Input) (z i j o : Bank),
        ModelCheckingDense.DenseTime x f t b a z i j o prices
          (C*x.game.transitionCount*f.decode.nodeCount) :=
  ModelCheckingDense.linear prices k p

theorem classification :
    (InP ExplicitComplete.language ∧ PHard ExplicitComplete.language) ∧
    ∀ prices, LinearTime prices :=
  ⟨ExplicitComplete.complete,modelChecking_linear⟩

end ATL.Complexity.AHK52
