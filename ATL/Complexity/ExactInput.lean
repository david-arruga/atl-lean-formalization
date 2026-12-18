import ATL.Complexity.ExactMarks

/-! Initial list representation at the end of validation and indexing. -/
namespace ATL.Complexity.ExactInput
open Encoding Instructions ExactControl ExactLayout OpPositions BitTrack ExactMarks
variable (x : FormulaInput)

def initial := line (field x.tree.mentions [] (List.finRange x.players)) (code x.tree)
def prefixWord := AuxHeader.aux ++ SATIndex.data x
def flags := marks clear (starts (prefixWord x).length (code x.tree))

theorem below (j : Nat) :
    flags x j = true ↔ j ∈ starts (prefixWord x).length (code x.tree) := by
  simp [flags,marked,clear,Int.ofNat_inj]

theorem layout :
    paint (flags x) 0 (AuxHeader.aux ++ encodeFormula x) = aux ++ initial x := by
  rw [SATIndex.split,← List.append_assoc]
  rw [← same_bits]
  change paint _ _ (prefixWord x ++ bits (code x.tree)) = _
  rw [cat,Nat.zero_add,stream x.tree.mentions _ _ _ (fun j _ => below x j),
    plain _ 0 (prefixWord x)]
  · have e := header x.tree.mentions
    simp only [prefixWord,SATIndex.data,show putHeader x.players (putHeader x.atoms []) =
      putHeader x.players [] ++ putHeader x.atoms [] by rw [← putHeader_append,List.nil_append],
      TapeView.raw,List.map_append] at *
    rw [← e]
    simp only [initial,line,rest,TapeView.raw,List.append_assoc,List.singleton_append]
    rfl
  · intro j _ hj
    apply Bool.eq_false_iff.mpr
    intro m
    have := ((ordered _ _).2 j ((below x j).mp m)).1
    omega

theorem length : (initial x).length = (encodeFormula x).length := by
  have e := congrArg List.length (layout x)
  simp [paint,aux,AuxHeader.aux] at e
  omega

theorem tape : TapeView.tape (aux ++ initial x) =
    BitTrack.tape (flags x) (Machine.initialTape (AuxHeader.aux ++ encodeFormula x)) := by
  rw [← layout]
  let w := AuxHeader.aux ++ encodeFormula x
  have len : w.length = (prefixWord x).length + (bits (code x.tree)).length := by
    unfold w prefixWord
    rw [SATIndex.split,← List.append_assoc,List.length_append]
    rw [← same_bits]; rfl
  funext i
  have bound (h : flags x i = true) : 0 ≤ i ∧ i < w.length := by
    obtain ⟨j,hj,rfl⟩ := (marked _ _ _).mp h |>.resolve_left (by simp [clear])
    have := ((ordered _ _).2 j hj).2
    omega
  change TapeView.tape (paint _ 0 w) i = pack _ (Machine.initialTape w i)
  by_cases a : i < 0
  · have no : flags x i = false := Bool.eq_false_iff.mpr fun h => by have := bound h; omega
    simp [TapeView.tape,Machine.initialTape,a,no,pack,GapTape.visible]
  by_cases b : i.toNat < w.length
  · simp [TapeView.tape,Machine.initialTape,a,paint,b,Int.toNat_of_nonneg (by omega : 0 ≤ i)]
  · have no : flags x i = false := Bool.eq_false_iff.mpr fun h => by have := bound h; omega
    simp [TapeView.tape,Machine.initialTape,a,paint,b,no,pack,GapTape.visible]

end ATL.Complexity.ExactInput
