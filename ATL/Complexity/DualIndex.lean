import ATL.Complexity.StampedData

/-! Simultaneous row and instruction indexing on a single integer tape.
The ordinary validator can still precede this promised machine. -/
namespace ATL.Complexity.DualIndex
open Encoding DecisionLink DecisionSeq ProgramIndex RowOffsets

abbrev machine := follow StampedData.machine (RowTrack.lift IndexPass.machine)
def tagged (x : GameInput) := RowTrack.tape (marks x) (result x)

theorem bound (n : Nat) :
    16*(n+2)^2+(50*(n+5)^6+n)+IndexPass.cost n ≤ 113*(n+5)^6 := by
  have a := ProgramIndex.budget n
  have b := Nat.le_trans (Nat.pow_le_pow_left (show n+2 ≤ n+5 by omega) 2)
    (Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide))
  have c : (n+5)^1 ≤ (n+5)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at c
  omega

theorem call (x : GameInput) :
    let w := encodeGame x
    ∃ t ≤ 113*(w.length+5)^6, Call machine 0 (Machine.initialTape w) t true w.length (tagged x) := by
  obtain ⟨t,a,h⟩ := StampedData.prefixCall x
  obtain ⟨u,b,g⟩ := StampedData.body x
  obtain ⟨v,c,z⟩ := IndexPass.enter x.players x.atoms (gap x) x.formula
  rw [← show encodeGame x = QueryReader.lead x.players x.atoms (gap x) ++
      putTree x.formula [] from ProgramIndex.split x] at c z
  exact ⟨_,Nat.le_trans (Nat.add_le_add (Nat.add_le_add a b) c) (bound _),
    pass (pass h g) (RowTrack.call (marks x) z)⟩

theorem rows (x : GameInput) (i : Int) :
    (RowTrack.read (tagged x i)).1 = true ↔ ∃ r, i = (RowLookup.first x r : Int) := by
  rw [tagged,RowTrack.tape,RowTrack.unpack]
  exact marked x i

theorem program (x : GameInput) (i : Int) :
    (RowTrack.read (tagged x i)).2 = result x i := by
  rw [tagged,RowTrack.tape,RowTrack.unpack]

theorem root (x : GameInput) : (data x).length ∈ startsAt x := by
  unfold startsAt
  have h : Instructions.code x.formula ≠ [] := by
    generalize x.formula = f
    cases f <;> simp [Instructions.code]
  cases e : Instructions.code x.formula with
  | nil => contradiction
  | cons => simp [OpPositions.starts]

end ATL.Complexity.DualIndex
