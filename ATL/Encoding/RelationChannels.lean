import ATL.Encoding.RelationPipeline

namespace ATL.Encoding.Listed.Relation.Validation
open Forward.Physical Reader.Serial Wire.Pull.Project

variable {K : Nat}

def start (K : Nat) (w : Word) : State K := .reading (Loader.boot K w)

def dispatch : Option Reader.Logs → State K
  | none => .reject
  | some l => .split (Split.install (Split.boot l))

def readCost (K B : Nat) := 2*K+55*B+7+1

theorem readRun (K : Nat) (w : Word) :
    Within (readCost K w.length) (start K w) (dispatch (Reader.read K w)) := by
  obtain ⟨n,h,f⟩ := Loader.firstHalt K w
  have g := segment State.reading Loader.run Loader.stopped (Loader.boot K w)
    n _ h rfl (by
      intro i e
      rw [tick,if_neg (by simp [e]),Loader.add i 1]
      rfl) f.live
  obtain ⟨⟨p,d⟩,e,s,o⟩ := f.endState
  rw [e] at g
  rw [← o]
  cases p <;> first | contradiction | exact g

def leftCall (z : Instance) : State K :=
  .left (Model.Checked.start (source (lhs z))) (place (Model.source (source (rhs z))))
    (place z.mask.toList.reverse)

def translated (x : Source) := place (Model.result x).reverse

def rightCall (z : Instance) : State K :=
  .right (translated (source (lhs z))) (Model.Checked.start (source (rhs z)))
    (place z.mask.toList.reverse)

def success (z : Instance) : State K :=
  .pass (translated (source (lhs z))) (translated (source (rhs z))) (place z.mask.toList.reverse)

def splitCost (B : Nat) := 6*B+6+1

theorem splitting (z : Instance) :
    Within (K := K) (splitCost (pair.bits z).length)
      (dispatch (some (Reader.stackImage z))) (leftCall z) := by
  obtain ⟨n,h,e,l⟩ := Split.first z
  have g := segment (K := K) State.split Split.after (fun s => Split.stopped s.phase)
    (Split.install (Split.boot (Reader.stackImage z))) n _ h rfl (by
      intro i a
      rw [tick,if_neg (by exact Bool.eq_false_iff.mp a),Split.plus i 1]
      rfl) l
  rw [e] at g
  exact g

theorem modelCall (x : Source) (N : Nat) (b : 2*Model.time x ≤ N)
    (f : Model.System → State K)
    (h : ∀ s, Model.Checked.endPhase s.phase = false → tick (f s) = f (Model.Checked.tick s)) :
    ∃ t, Model.Checked.Answer x t ∧ Within (N+1) (f (Model.Checked.start x)) (tick (f t)) := by
  obtain ⟨n,a,e,l⟩ := Model.Checked.halts x
  refine ⟨_,e,segment f Model.Checked.drive (fun s => Model.Checked.endPhase s.phase)
    (Model.Checked.start x) n N (by omega) rfl ?_ l⟩
  intro i t
  rw [h _ t,Model.Checked.plus i 1]
  rfl

theorem leftRun (z : Instance) (cap : z.left.players.val ≤ K) :
    Within (work K (pair.bits z).length+1) (leftCall z)
      (if accepted (lhs z) then rightCall z else (.reject : State K)) := by
  obtain ⟨s,a,b⟩ := modelCall (K := K) _ _ (costs z K cap).1
    (fun s => .left s (place (Model.source (source (rhs z)))) (place z.mask.toList.reverse))
    (by intro s h; rw [tick,if_neg (Bool.eq_false_iff.mp h)])
  rcases a with ⟨ok,rfl⟩ | ⟨bad,e⟩
  · rw [if_pos ((accepted_iff _).mpr ok)]
    simp only [Model.final,Wire.Pull.Project.push,List.append_nil] at b
    exact b
  · rw [if_neg (mt (accepted_iff _).mp bad)]
    rw [tick,e] at b
    exact b

theorem rightRun (z : Instance) (cap : z.left.players.val ≤ K) :
    Within (work K (pair.bits z).length+1) (rightCall z)
      (if accepted (rhs z) then success z else (.reject : State K)) := by
  obtain ⟨s,a,b⟩ := modelCall (K := K) _ _ (costs z K cap).2
    (fun s => .right (translated (source (lhs z))) s (place z.mask.toList.reverse))
    (by intro s h; rw [tick,if_neg (Bool.eq_false_iff.mp h)])
  rcases a with ⟨ok,rfl⟩ | ⟨bad,e⟩
  · rw [if_pos ((accepted_iff _).mpr ok)]
    simp only [Model.final,Wire.Pull.Project.push,List.append_nil] at b
    exact b
  · rw [if_neg (mt (accepted_iff _).mp bad)]
    rw [tick,e] at b
    exact b

end ATL.Encoding.Listed.Relation.Validation
