import ATL.Complexity.SATSizeProbe

/-! Independent access to the unary size arguments. The profile body
stays blank until the two arguments have been filled. -/
namespace ATL.Complexity.SATSizeTrack
open DecisionLink TrackProduct SATProfileStrip SATProfileAppend SATProfileBuild

abbrev Aux := Tape alphabet
abbrev Cell := Tape 1
def packArgs (n w : Cell) : Aux := tape (tape (ready []) w) n
def place (players : Bool) (other active : Cell) :=
  if players then packArgs active other else packArgs other active

def select {q : Nat} (players : Bool) (M : Machine q 1) : Machine q alphabet :=
  if players then lift (plain SATProfileField.small 1) M
  else let op := lift SATProfileBuild.view (lift (plain 1 1) M)
       op

theorem change {q : Nat} {M : Machine q 1} {i j : Int} {t : Nat} {y : Bool}
    {s u : Cell} (players : Bool) (other : Cell) (h : Call M i s t y j u) :
    Call (select players M) i (place players other s) t y j (place players other u) := by
  cases players
  · exact TrackProduct.call SATProfileBuild.view other (TrackProduct.call (plain 1 1) (ready []) h)
  · exact TrackProduct.call (plain SATProfileField.small 1) (tape (ready []) other) h

def segment (k : Nat) := sep :: bits false k
def units (players : Bool) (k : Nat) := if players then k else k+k
def add (players : Bool) := if players then
    (⟨_,machine (.input false)⟩ : Σ q, Machine q 1)
  else ⟨_,DecisionSeq.follow (machine (.input false)) (machine (.input false))⟩

theorem unit (k : Nat) : Call (machine (.input false)) 0 (ready (segment k)) (2*k+5)
    true 0 (ready (segment (k+1))) := by
  have p := SATProfileAppend.call (.input false) (segment k)
    (by simp [segment,bits,sep,List.mem_replicate])
  rw [show (segment k).length = k+1 by simp [segment,bits],
    show segment k ++ [.input false] = segment (k+1) by
      simp only [segment,List.cons_append,bits,List.replicate_succ'],
    show 2*(k+1)+3 = 2*k+5 by omega] at p
  exact p

theorem step (players : Bool) (k : Nat) :
    ∃ t ≤ 8*k+12, Call (add players).2 0 (ready (segment (units players k)))
      t true 0 (ready (segment (units players (k+1)))) := by
  cases players
  · have p := DecisionSeq.pass (unit (k+k)) (unit (k+k+1))
    simp only [units,Bool.false_eq_true,if_false,show k+1+(k+1) = k+k+1+1 by omega]
    exact ⟨_,by omega,p⟩
  · exact ⟨_,by omega,unit k⟩

theorem begin_call :
    Call (machine sep) 0 (ready []) 3 true 0 (ready (segment 0)) :=
  SATProfileAppend.call sep [] (by simp)

theorem finish (k : Nat) :
    Call (machine sep) 0 (ready (segment k)) (2*k+5) true 0 (SATProfileRepeat.arg k 0) := by
  have p := SATProfileAppend.call sep (segment k)
    (by simp [segment,bits,sep,List.mem_replicate])
  have e : segment k ++ [sep] = body k (code k 1 0) := by
    rw [zero]; simp [segment,body,field,bits]
  rw [show (segment k).length = k+1 by simp [segment,bits],e,
    show 2*(k+1)+3 = 2*k+5 by omega] at p
  unfold SATProfileRepeat.arg frame
  rw [List.reverse_nil,List.nil_append,← List.cons_append,pad]
  exact p

end ATL.Complexity.SATSizeTrack
