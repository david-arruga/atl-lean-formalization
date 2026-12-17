import ATL.Complexity.SATIndex
import ATL.Complexity.ReverseRoute

/-! Exact marks and a reverse traversal of every constructor occurrence.
The traversal charges navigation separately from the work at each node. -/
namespace ATL.Complexity.SATMarks
open Encoding Instructions DecisionLink SATIndex BitTrack OpPositions

variable (x : FormulaInput)

theorem marked_iff (i : Int) :
    (BitTrack.read (result x i)).1 = true ↔ ∃ j ∈ positions x, i = j := by
  unfold result BitTrack.tape
  rw [unpack]
  dsimp only
  rw [marked,ProgramMarks.offset]
  simp only [clear,Bool.false_eq_true,false_or,List.mem_map,positions]
  constructor
  · rintro ⟨_,⟨j,h,rfl⟩,e⟩
    exact ⟨j,h,by omega⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨2+j,⟨j,h,rfl⟩,by omega⟩

theorem contents (i : Int) :
    (BitTrack.read (result x i)).2 = SATPrefix.padded (encodeFormula x) i := by
  unfold result BitTrack.tape
  rw [unpack]
  rfl

theorem unchanged (i : Nat) :
    (BitTrack.read (result x i)).2 = Machine.initialTape (encodeFormula x) i := by
  rw [contents,SATPrefix.cells,if_neg (by omega),if_neg (by omega)]

theorem loaded :
    (positions x).reverse.map (fun i =>
      (Instructions.read x.players x.atoms ((encodeFormula x).drop i)).map Prod.fst) =
      (code x.tree).reverse.map some := by
  have h := OpPositions.decode (data x) (code x.tree)
  rw [show bits (code x.tree) = putTree x.tree [] from same_bits ..,← SATIndex.split] at h
  rw [positions,List.map_reverse,h,List.map_reverse]

theorem size : (positions x).reverse.length = x.tree.decode.nodeCount := by
  have e := congrArg List.length (loaded x)
  simpa [code_length] using e

theorem pending :
    RemainingMarks.Pending (result x) (encodeFormula x).length (positions x).reverse := by
  obtain ⟨ord,range⟩ := ordered (data x).length (code x.tree)
  refine ⟨?_,?_,?_,?_,List.pairwise_reverse.mpr ord⟩
  · constructor
    · apply Bool.eq_false_iff.mpr
      simp [marked_iff]
    · intro _
      rw [contents]
      rfl
  · intro k l u
    rw [contents,SATPrefix.cells]
    split
    · simp
    split
    · simp
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    rw [Machine.initialTape_get _ _ (by omega)]
    simp
  · intro k _ _
    simp only [marked_iff,List.mem_reverse]
  · intro j mem
    have r := (range j (List.mem_reverse.mp mem)).2
    rw [SATIndex.split,List.length_append]
    exact Nat.lt_of_lt_of_le r (by simp [OpPositions.bits,Instructions.same_bits])

theorem traverse :
    let b := (encodeFormula x).length
    let l := x.tree.decode.nodeCount
    ReverseRoute.Trace (result x) b (positions x).reverse (b+4+l) ∧
    Call ReverseRoute.walk b (result x) (b+5+3*l) true (-3) (result x) := by
  have h := ReverseRoute.trace (pending x)
  have w := ReverseRoute.realize h
  rw [size] at h w
  refine ⟨h,?_⟩
  rw [show ∀ n l : Nat, n+5+3*l = n+4+l+2*l+1 by intros; omega]
  exact w

end ATL.Complexity.SATMarks
