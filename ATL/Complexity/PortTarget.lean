import ATL.Complexity.PortOutput
import ATL.Complexity.HardFullWriter

/-! The canonical EXPTIME source generator uses the input word
alone. Its auxiliary source exponents can all be zero. -/
namespace ATL.Complexity.StackPort
open Encoding ATSRetained.Family

theorem target {n a : Nat} (M : Machine n a) (d : Nat) :
    Emit (source 0 0 0) (HardWriter.target M d) := by
  have g : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  exact output g (HardFullWriter.timed M d)

end ATL.Complexity.StackPort
