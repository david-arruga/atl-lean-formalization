import ATL.Complexity.ExactRun

/-! Translate the list proof by three cells. This removes its left
blank and aligns the auxiliary header with positions −2 and −1. -/
namespace ATL.Complexity.ExactTape
open Encoding ExactControl TapeView ExactReturn ExactInput TapeShift DecisionLink

theorem blank (w : Strip21) (i : Int) :
    TapeView.tape (.blank :: w) (i+1) = TapeView.tape w i := by
  unfold TapeView.tape
  by_cases h : i < 0
  · rw [if_pos h]
    split
    · rfl
    · rw [show (i+1).toNat = 0 by omega]; rfl
  · rw [if_neg h,if_neg (by omega),show (i+1).toNat = i.toNat+1 by omega]
    rfl

theorem before (x : FormulaInput) :
    shift 3 (stop machine.start (initial x)) =
      ⟨machine.start,(encodeFormula x).length,SATIndex.result x⟩ := by
  simp only [shift,stop,view,List.reverse_append,List.reverse_reverse,List.length_append,
    List.length_reverse,ExactInput.length,List.length_cons,List.length_nil]
  congr 1
  · omega
  · funext i
    rw [ExactDelete.pad]
    change TapeView.tape (.blank :: (ExactLayout.aux ++ initial x)) (i+3) = _
    rw [show i+3 = (i+2)+1 by omega,blank,ExactInput.tape]
    have eq : (prefixWord x).length = 2+(SATIndex.data x).length := List.length_append
    unfold flags
    rw [eq]
    rfl

theorem afterPack (w : Word) :
    shift 3 (ExactPack.done w) = ⟨27,0,Machine.initialTape w⟩ := by
  simp only [shift,ExactPack.done,view]
  congr 1
  funext i
  change TapeView.tape (.blank :: .blank :: .blank :: (raw 21 w ++ [.blank])) (i+3) = _
  rw [show i+3 = i+1+1+1 by omega,blank,blank,blank,TapeSweep.pad]

theorem call (x : FormulaInput) :
    ∃ t ≤ ExactRun.cost (encodeFormula x).length,
      Call machine (encodeFormula x).length (SATIndex.result x) t true 0
        (Machine.initialTape (encodeFormula x.tight)) := by
  obtain ⟨t,le,path⟩ := ExactRun.path x
  have q := translate 3 path
  rw [before,afterPack] at q
  exact ⟨t,le,27,q,rfl⟩

end ATL.Complexity.ExactTape
