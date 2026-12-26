import ATL.Encoding.GuardedLinear
import ATL.Encoding.GuardedLiteral

namespace ATL.Encoding.Guarded.Compression
open Listed.Forward Listed.Wire.Pull.Project.Expand

/-- All three charges use the original input size. -/
example (x : Input) :
    let b := 2^(4*(x.players.val+x.atoms.val+Boundary.implicitSize x)+24)
    let y := (normalize x).out
    y.write.out.length ≤ b ∧ front x ≤ b ∧ front x+y.second ≤ b ∧
    front x+Full.duration y.explicit ≤ b := by
  intro b y
  have v : front x ≤ b := Nat.le_trans (Nat.le_add_right ..) (literalLinear x)
  have f : y.write.cost ≤ front x := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (budget x))) (Nat.le_add_left ..)
  exact ⟨Nat.le_trans y.write_length (Nat.le_trans f v),v,sharedLinear x,literalLinear x⟩


end ATL.Encoding.Guarded.Compression
