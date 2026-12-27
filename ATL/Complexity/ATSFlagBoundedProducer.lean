import ATL.Complexity.ATSFlagTableau
import ATL.Complexity.ATSFlagTransfer

/-! The bounded producer is unconditional. Every source word produces
a legal one-step instance. This proves hardness under the target
promise, without supplying a total validity recognizer. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSClauses ATSVerifier ATSVerifier.Family
variable {X : Type} {C : Context X} {H p : X → Nat} {n a : Nat} {w : X → Word}
  (M : Machine n a)

theorem boundedForm (h : Num C H) (z : Num C p) (e : Emit C w) :
    FormOf C (m:=fun x => p x+1+ATSVerifier.count n a (H x) (p x))
      (fun x => (Bounded.generateAll M (H x) (p x) (w x)).out) := by
  simp only [Bounded.generateAll,Choice.writer_out,generate_out]
  have k := plusOne z
  exact combine k (m:=fun x => ATSVerifier.count n a (H x) (p x))
    (s:=fun x i => ATSVerifier.count n a (H x) i.val)
    (fun x => Bounded.fits n a (H x) (p x))
    (f:=fun x i => formula M (H x) i.val (w x))
    (formulaOf M (C:=extend k) (H:=fun t => H t.1) (p:=fun t => t.2.val)
      (w:=fun t => w t.1) (lift k h) (index k) (lift k e))

theorem boundedTable (k d : Nat) :
    Writes 0 k (exponent k d)
      (fun w => Access.sequence id (table (CNF.translate (ATSPrintDimensions.clauses M k d w)))) := by
  let j := exponent k d
  let D := source 0 k j
  let H := fun w : Word => (w.length+2)^j
  let p := fun w : Word => (w.length+2)^k
  have h : Num D H := input D (some ATSOracleTape.Setup.Axis.horizon)
  have z : Num D p := input D (some ATSOracleTape.Setup.Axis.witness)
  have e : Emit D id := input D (some ATSOracleTape.Setup.Axis.word)
  exact (source_iff _ _ _ _).mp (translate (plus (plusOne z) (countNum n a h z))
    (boundedForm M h z e))

end ATL.Complexity.ATSRetained.Family

namespace ATL.Complexity.ATSRetained

theorem boundedFlags : BoundedFlags :=
  fun M k d => Family.fromTable M k d (Family.boundedTable M k d)

theorem boundedHard {L : Language} (h : InNP L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSOnWords.Promised (f w) ∧ (ATSOnWords.Pre (f w) ↔ L w) ∧
        (ATSOnWords.Holds (f w) ↔ L w) :=
  boundedFlags.legal h

end ATL.Complexity.ATSRetained
