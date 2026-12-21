import ATL.Encoding.RelationPairDriver

namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Physical

variable {K : Nat} {back : Bool}

theorem groupLink (s : Indexed.State K) (h : (Indexed.machine K).stopped s = false) :
    (machine K back).tick (.group s) = .group ((Indexed.machine K).tick s) := by
  change Indexed.stopped s = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

theorem countLink (i j x y o : Tape) (s : Cell.System RepeatCount.build)
    (h : (Cell.device RepeatCount.build).stopped s = false) :
    (machine K back).tick (.count i j x y o s) =
      .count i j x y o ((Cell.device RepeatCount.build).tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

theorem menusLink (i j n w o : Tape) (s : Turn × Turn) (h : pairFlip.stopped s = false) :
    (machine K back).tick (.menus i j n w o s) = .menus i j n w o (pairFlip.tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

theorem roundsLink (s : Stages.State back) (h : (Stages.machine back).stopped s = false) :
    (machine K back).tick (.rounds s) = .rounds ((Stages.machine back).tick s) := by
  change Stages.stopped s = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

theorem installLink (s : Turn) (h : flip.stopped s = false) :
    (machine K back).tick (.install s) = .install (flip.tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

end ATL.Encoding.Listed.Relation.VM.Pipeline
