import ATL.Complexity.FirstAtom
import ATL.Complexity.StackCriterion

/-! At readout the game data can be consumed destructively. Locate
the end of the start field while preserving the singleton stack. -/
namespace ATL.Complexity.ReadoutPrefix
open Encoding Block RegionTape ProgramIndex DecisionLink DecisionSeq FencedPrefix

variable (x : GameInput) (r : RegionPass.Report x.states.val)

def headBits := GameHeaders.bits x.players x.atoms x.states []
def pos := GameHeaders.consumed x.players x.atoms x.states
def word := headBits x ++ putIndex x.start []
def limit := pos x + indexWidth x.states.val

theorem lengths : (headBits x).length = pos x ∧ (word x).length = limit x := by
  simp [headBits,word,pos,limit,GameHeaders.length,putIndex_length]

theorem front : ∃ w, data x = word x ++ w := by
  simp [data,gap,QueryReader.lead,headBits,word,GameHeaders.bits,index]

theorem cap : limit x ≤ (data x).length ∧ (data x).length ≤ (encodeGame x).length := by
  obtain ⟨w,e⟩ := front x
  simp only [ProgramIndex.split,e,List.length_append,(lengths x).2]
  omega

theorem good : PrefixTrack.Valid (layout x [r]) := by
  intro i
  change Good (store _ _ i)
  by_cases e : i < origin (cells [r]) ∨ -3 ≤ i
  · rw [store,RegionTape.outside _ _ _ _ (by unfold origin at *; omega)]
    exact (FencedPrefix.indexed ..).1
  · exact stored [r] _ (CellSweep.through _ _ _ _ (by omega) (by unfold origin at *; omega))

theorem fits : PrefixCursor.Fits (PrefixTrack.view (layout x [r])) (encodeGame x) := by
  constructor
  · intro i l
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le l
    rw [PrefixTrack.view,layout,keep _ _ _ (by omega),(FencedPrefix.indexed x j).2,
      ProgramMarks.unchanged,project]
  · refine ⟨(cells [r]).length+3,fun i l => ?_⟩
    rw [PrefixTrack.view,layout,store,RegionTape.outside _ _ _ _ (.inl (by unfold origin; omega)),
      vacant _ _ (by omega)]
    rfl

abbrev machine := follow FirstAtom.toZero PrefixCursor.machine

theorem call :
    let n := (encodeGame x).length
    ∃ t ≤ 3+8*(n+2)^2, Call machine (-3) (layout x [r]) t true (limit x) (layout x [r]) := by
  obtain ⟨w,e⟩ := front x
  have eq : encodeGame x = GameHeaders.bits x.players x.atoms x.states
      (putIndex x.start [] ++ (w ++ payload x)) := by
    rw [ProgramIndex.split,e]; simp [word,headBits,GameHeaders.bits]
  have z := fits x r
  rw [eq] at z
  obtain ⟨t,l,p⟩ := PrefixCursor.advance _ _ _ _ _ (by simp [putIndex_length]) _ (good x r) z
  rw [← eq] at l
  have := WidthCheck.quadratic (encodeGame x).length
  exact ⟨_,by omega,pass (FirstAtom.cross _) p⟩

end ATL.Complexity.ReadoutPrefix
