import ATL.Encoding.ArrivalCommonMenu

/-! Reusable counter restoration, label copy, input rewind and output
reversal. Each empty-stack test also costs a transition. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner

def Frame.restored (d : Frame) : Frame :=
  {d with players := d.players + d.used, used := 0}

theorem bumped (d : Frame) (h : 0 < d.players) : d.bump.restored = d.restored := by
  simp [Frame.bump,Frame.restored]
  omega

theorem restorePlayers (a : Bool) (d : Frame) (s : Word) (l : Log) :
    run (d.used+1) (state (.restorePlayers a) d s l 0 0) =
      state (if a then .rewind else .flush) d.restored s l 0 0 := by
  obtain ⟨o,r,p,k,n,w⟩ := d
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change run (n+1+1) _ = state _ ⟨o,r,p,k+(n+1),0,w⟩ s l 0 0
    rw [run,show k+(n+1) = k+1+n by omega]
    exact ih (k+1)

theorem rewind (d : Frame) (x s b : Word) :
    run (x.length+1) (state .rewind d s ⟨x,b⟩ 0 0) =
      state (.labels false) d (x.reverse ++ s) ⟨[],b⟩ 0 0 := by
  induction x generalizing s with
  | nil => rfl
  | cons c x ih =>
    rw [List.length_cons,run,List.reverse_cons,List.append_assoc]
    exact ih (c::s)

theorem flush (d : Frame) (x s : Word) :
    run (x.length+1) (state .flush d s ⟨[],x⟩ 0 0) =
      state .rows {d with out := x.reverse ++ d.out} s ⟨[],[]⟩ 0 0 := by
  induction x generalizing d with
  | nil => rfl
  | cons c x ih =>
    rw [List.length_cons,run,List.reverse_cons,List.append_assoc]
    exact ih {d with out := c::d.out}

theorem restoreLabels (a : Bool) (d : Frame) (s : Word) (l : Log) (n : Nat) :
    run (n+1) (state (.restoreLabels a) d s l 0 0 0 n) =
      state (.players a) {d with labels := d.labels+n} s l 0 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [run,show d.labels+(n+1) = d.labels+1+n by omega]
    exact ih {d with labels := d.labels+1}

theorem labelBits (a : Bool) (d : Frame) (x s : Word) (l : Log) (n : Nat) :
    run (x.length+1) (state (.labels a) {d with labels := x.length} (x ++ s) l 0 0 0 n) =
      state (.restoreLabels a) {d with labels := 0} s (l.write a a x) 0 0 0 (n+x.length) := by
  induction x generalizing l n with
  | nil => rw [write_nil]; rfl
  | cons b x ih =>
    rw [List.length_cons,run,show n + (x.length+1) = n+1+x.length by omega]
    have h := ih (l.write a a [b]) (n+1)
    rw [write_append] at h
    cases a <;> exact h

def labelCost (p : Nat) := (p+1)+(p+1)

theorem labels (a : Bool) (d : Frame) (x s : Word) (l : Log) (h : x.length = d.labels) :
    run (labelCost d.labels) (state (.labels a) d (x ++ s) l 0 0) =
      state (.players a) d s (l.write a a x) 0 0 := by
  have g := labelBits a d x s l 0
  rw [h,Nat.zero_add] at g
  rw [labelCost,add,g,restoreLabels]
  simp

def returnCost (n len : Nat) := (n+1)+(len+1)

theorem back (d : Frame) (x s b : Word) :
    run (returnCost d.used x.length)
      (state (.restorePlayers true) d s ⟨x.reverse,b⟩ 0 0) =
      state (.labels false) d.restored (x ++ s) ⟨[],b⟩ 0 0 := by
  have h := rewind d.restored x.reverse s b
  rw [List.length_reverse,List.reverse_reverse] at h
  rw [returnCost,add,restorePlayers]
  exact h

end ATL.Encoding.Listed.Forward.Common.Scanner
