import ATL.Satisfiability.FlatBoundary

/-! Switch the same one-bit matrix between the universal and
final existential blocks. Also test the positive-carrier boundary. -/
namespace ATL.Flat.Checks

def bit : Form 0 1 := .atom 0

example : (reduce (universal 0 1) bit).TightSatisfiable := by
  apply (three_iff (r:=0) (t:=1) (by decide) bit trivial).mp
  exact ⟨fun _ => false,fun _ => ⟨fun _ => true,rfl⟩⟩

example : ¬(reduce (universal 1 0) bit).TightSatisfiable := by
  rw [← three_iff (r:=1) (t:=0) (by decide) bit trivial]
  rintro ⟨_,g⟩
  obtain ⟨_,e⟩ := g (fun _ => false)
  exact Bool.false_ne_true e

example : three 0 0 (.atom 0 : Form 1 0) :=
  ⟨fun _ => true,fun _ => ⟨fun _ => false,rfl⟩⟩

example : ¬(reduce (universal 0 0) (.atom 0 : Form 1 0)).TightSatisfiable :=
  noPlayers _

#guard (reduce (universal 0 1) bit).nodeCount == 33
#guard (reduce (universal 0 0) (.atom 0 : Form 1 0)).nodeCount == 30

end ATL.Flat.Checks
