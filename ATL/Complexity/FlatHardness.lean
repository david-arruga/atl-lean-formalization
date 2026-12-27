import ATL.Complexity.ATSCheckedCases
import ATL.Complexity.FlatPrintOutput

/-! Hardness for the full three-block class. The ordinary timed
machine only receives the source word. All dimensions and masks are
computed before serialization. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSVerifier ATSRetained ATSRetained.Family ATSOracleTape.Setup
variable {n a : Nat} (M : Machine n a)

def writer (s j u e : Nat) (w : Word) :=
  let p := (w.length+2)^s
  let r := (w.length+2)^j
  let k := (w.length+2)^u
  let H := (w.length+2)^horizonExp s j u e
  print p r (formula M H (p+r+k) w) (by unfold count; omega) (Nat.pow_pos (by omega))

theorem nonempty (x : FormulaInput) : encodeFormula x ≠ [] := by
  intro e
  have t := congrArg List.length e
  rw [encodeFormula_length,List.length_nil] at t
  omega

theorem timed (s j u e : Nat) : HardWriter.Timed (writer M s j u e) := by
  let i := horizonExp s j u e
  let B := ATSRetained.Family.source s j i
  have h : Num B (fun w : Word => (w.length+2)^i) := input B (some Axis.horizon)
  have x : Num B (fun w : Word => (w.length+2)^s) := input B (some Axis.rounds)
  have y : Num B (fun w : Word => (w.length+2)^j) := input B (some Axis.witness)
  have z : Emit B id := input B (some Axis.word)
  have k := ATSPromise.power (plus (size z) (constant B 2)) u
  have l := plus (plus x y) k
  have a := emitPrint x y (countNum n a h l) (formulaOf M h l z)
    (fun _ => by unfold count; omega) (fun _ => Nat.pow_pos (by omega))
  apply Implicit.Projection.port ((source_iff s j i _).mp a)
  exact nonempty _

theorem hardness {L : Language} (h : InSigma3P L) : HardWriter.Reduces L language := by
  obtain ⟨V,s,j,u,⟨e,n,a,T,dec⟩,g⟩ := h
  refine ⟨_,timed T s j u e,fun w => ?_⟩
  obtain ⟨f,c⟩ := horizon s j u e w.length
  unfold writer
  rw [print_iff]
  exact (tableau T dec w f c).trans (g w).symm

end ATL.Complexity.FlatSAT
