import ATL.Complexity.IndexedAtom

/-! Branch on the projected data bit and retain all tracks. Only
the new entry control changes the observation of the original branch. -/
namespace ATL.Complexity.IndexedBit
open DecisionLink DecisionSeq TickPath BitDispatch

variable {n m : Nat} (M : Machine n 45) (N : Machine m 45)

def choose : Machine (n+m+1+1) 45 where
  start := 0
  answer := ControlCase.pick none (guarded (sum M N)).answer
  transition := ControlCase.pick (fun x =>
    match (BitTrack.read (RowTrack.read x).2).2 with
    | .input b => ⟨(if b then right n N.start else low m M.start).succ.succ,x,.right⟩
    | _ => ⟨(0 : Fin (n+m+1)).succ,x,.stay⟩)
    (fun p x => retarget Fin.succ ((guarded (sum M N)).transition p x))

theorem leftEmbed : Embeds M (choose M N) (fun p => (low m p).succ.succ) := by
  intro x live
  simp [Machine.tick,rename,choose,ControlCase.agrees,guarded,sum,low,retarget,live]

theorem rightEmbed : Embeds N (choose M N) (fun p => (right n p).succ.succ) := by
  intro x live
  have h : ¬ n+x.control.val < n := by omega
  simp [Machine.tick,rename,choose,ControlCase.agrees,guarded,sum,right,retarget,live,h]

variable {M N} {i j : Int} {s v : Tape 45} {t : Nat} {b : Bool}

theorem zero (N : Machine m 45) (x : (BitTrack.read (RowTrack.read (s i)).2).2 = .input false) (h : Call M (i+1) s t b j v) :
    Call (choose M N) i s (1+t) b j v := by
  obtain ⟨q,p,e⟩ := h
  have a := InputCursor.unchanged (M := choose M N) (p := 0)
    (q := (low m M.start).succ.succ) (m := .right) rfl (show s i = s i from rfl) (by simp [choose,x])
  exact ⟨_,join a (transfer (leftEmbed M N) p),by simp [choose,ControlCase.agrees,guarded,sum,low,e]⟩

theorem one (M : Machine n 45) (x : (BitTrack.read (RowTrack.read (s i)).2).2 = .input true) (h : Call N (i+1) s t b j v) :
    Call (choose M N) i s (1+t) b j v := by
  obtain ⟨q,p,e⟩ := h
  have a := InputCursor.unchanged (M := choose M N) (p := 0)
    (q := (right n N.start).succ.succ) (m := .right) rfl (show s i = s i from rfl) (by simp [choose,x])
  exact ⟨_,join a (transfer (rightEmbed M N) p),
    by simp [choose,ControlCase.agrees,guarded,sum,right,e,show ¬ n+q.val < n by omega]⟩

def rewind : Machine 4 45 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x := ⟨if p == 0 then 1 else if p == 1 then 2 else 3,x,.left⟩

theorem back (i : Int) (s : Tape 45) :
    Call rewind (i+1+1+1) s 3 true i s := by
  have move (j : Int) (p q : Fin 4) (live : rewind.answer p = none)
      (cmd : ∀ x, rewind.transition p x = ⟨q,x,.left⟩) :
      Path rewind ⟨p,j+1,s⟩ 1 ⟨q,j,s⟩ := by
    have a := InputCursor.unchanged live (show s (j+1) = _ from rfl) (cmd _)
    rw [show j+1+Motion.left.offset = j by simp [Motion.offset]; omega] at a
    exact a
  exact ⟨3,join (join (move (i+1+1) 0 1 rfl (fun _ => rfl))
    (move (i+1) 1 2 rfl (fun _ => rfl))) (move i 2 3 rfl (fun _ => rfl)),rfl⟩

end ATL.Complexity.IndexedBit
