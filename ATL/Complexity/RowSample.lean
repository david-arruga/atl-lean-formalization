import ATL.Complexity.RowLookup

/-! A complete label access from the start of a row. The instruction
fence remains available to the caller, even after the stack grows. -/
namespace ATL.Complexity.RowSample
open Encoding LabelAddress RowLookup AtomSite RegionTape DecisionLink DecisionSeq

abbrev machine := follow LabelControl.machine CopyLabel.machine

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (i : Fin x.states.val)

theorem safe (h : Here x j a) : StackTrip.Safe (fixed x j) (address x i a) := by
  have lt := before x j a i h
  have cap := (span x j a h).1
  constructor
  · intro k l
    rw [fixed,RegionTape.write,if_neg (by omega)]
    exact StackTravel.indexed _ _ l
  · intro k l u
    rw [fixed,RegionTape.write,if_neg (by omega)]
    exact ReturnMark.safe x k l (by omega)

def cost (s : Nat) := time x j a i + (2*s+2*address x i a+13)

theorem call (h : Here x j a) (ys : Strip) (dense : Symbol.blank ∉ ys) :
    Call machine (first x i) (store (fixed x j) ys) (cost x j a i ys.length)
      true (address x i a) (store (fixed x j) (.input (x.rows i).labels[a.val] :: ys)) := by
  have lt := before x j a i h
  have hit : fixed x j (address x i a) = .input (x.rows i).labels[a.val] := by
    rw [fixed,RegionTape.write,if_neg (by omega)]
    exact (source x i a).2
  exact pass (seek x j a i h ys) (CopyLabel.framed _ _ _ _ (safe x j a i h) hit dense)

theorem bound (h : Here x j a) (s : Nat) :
    let n := (encodeGame x).length
    cost x j a i s ≤ (n+1)*(4*n+7)+4*n+2*s+15 := by
  have p := RowLookup.bound x j a i h
  have l := (source x i a).1
  dsimp only [cost] at *
  omega

end ATL.Complexity.RowSample
