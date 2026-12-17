import ATL.Complexity.SATDispatch

/-! The physical interface expects a classified tape with two persistent
addresses already pinned. The caller supplies only the two finite tags
to select a machine. Each test restores the entire tape. -/
namespace ATL.Complexity.SATEntryTest
open Encoding SATPins SATTracks SATRoute DecisionLink SATSite SATVirtual SATFlags

def machine (k l : Kind) :=
  SATPhysical.convert (TrackProduct.lift out (SATDispatch.choose (origin .left) (origin .right) k l).2)

def pinned (x : FormulaInput) (p : Pins) :=
  SATPhysical.physical (TrackProduct.tape (fill x blank (SATIndex.positions x).reverse)
    (box p empty (SATIndex.result x)))

def bound (n : Nat) := 84*(n+5)^5 + 8*n^2 + 107*n + 227

theorem clock (n : Nat) : SATDispatch.budget n = bound n := by
  simp only [SATDispatch.budget,SATGuard.price,SATWindow.cost,SATClear.budget,
    SATEqual.price,SATEnd.budget,bound,Nat.pow_two,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,← Nat.mul_assoc,Nat.mul_comm n 4,Nat.mul_comm n 25]
  rw [Nat.mul_assoc 8 n n,Nat.mul_assoc 4 n n]
  omega

variable {x : FormulaInput} {e f : Entry}
local notation "B" => List.length (encodeFormula x)

theorem clean : pinned x empty = SATDistinct.output x := rfl

theorem site (h : e ∈ entries x) :
    ∃ g, At x e.addr g ∧ e.kind ∈ kinds (SATIntervals.payload g) := by
  obtain ⟨m,l⟩ := member h
  have a : Mark x e.addr := by simp [Mark,SATMarks.marked_iff,Int.ofNat_inj,m]
  obtain ⟨g,u⟩ := atMark a
  exact ⟨g,u,by rw [← u.word]; exact l⟩

theorem call (pos : 0 < x.players) (h : e ∈ entries x) (r : f ∈ entries x)
    (p : Pins) (a : p .left = some e.addr) (b : p .right = some f.addr)
    (i : Nat) (hi : i ≤ B) :
    ∃ t ≤ bound B, ∃ j : Nat, j ≤ B ∧ Call (machine e.kind f.kind)
      i (pinned x p) t (key x e == key x f) j (pinned x p) := by
  obtain ⟨g,u,l⟩ := site h
  obtain ⟨y,v,k⟩ := site r
  obtain ⟨t,le,j,hj,path⟩ := SATDispatch.dispatch pos (start a u.1) (start b v.1)
    u v l k i hi
  rw [clock] at le
  rw [key,key,u.word,v.word]
  exact ⟨t,le,j,hj,SATPhysical.call (TrackProduct.call out _ path)⟩

end ATL.Complexity.SATEntryTest
