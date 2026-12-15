import ATL.Complexity.BitRows

/-! A finite-control branch on the next input bit. Missing input
rejects in one tick. Both branches share the original tape. -/
namespace ATL.Complexity.BitDispatch
open Encoding DecisionLink DecisionSeq TapeReader TickPath

variable {n m a : Nat} (M : Machine n a) (N : Machine m a)

def low (m : Nat) (p : Fin n) : Fin (n+m) := ⟨p.val,by omega⟩

def sum : Machine (n+m) a where
  start := low m M.start
  answer p := if h : p.val < n then M.answer ⟨p.val,h⟩ else N.answer ⟨p.val-n,by omega⟩
  transition p x := if h : p.val < n then retarget (low m) (M.transition ⟨p.val,h⟩ x)
    else retarget (right n) (N.transition ⟨p.val-n,by omega⟩ x)

def branch : Machine (n+m+1+1) a where
  start := 0
  answer := ControlCase.pick none (guarded (sum M N)).answer
  transition := ControlCase.pick (fun x =>
    match x with
    | .input b => ⟨(if b then right n N.start else low m M.start).succ.succ,x,.right⟩
    | _ => ⟨(0 : Fin (n+m+1)).succ,x,.stay⟩)
    (fun p x => retarget Fin.succ ((guarded (sum M N)).transition p x))

theorem first : Embeds M (branch M N) (fun p => (low m p).succ.succ) := by
  intro x live
  simp [Machine.tick,rename,branch,ControlCase.agrees,guarded,sum,low,retarget,live]

theorem second : Embeds N (branch M N) (fun p => (right n p).succ.succ) := by
  intro x live
  have h : ¬ n+x.control.val < n := by omega
  simp [Machine.tick,rename,branch,ControlCase.agrees,guarded,sum,right,retarget,live,h]

variable {M N} {i j : Int} {s v : Tape a} {t : Nat} {b : Bool}

theorem zero (N : Machine m a) (x : s i = .input false) (h : Call M (i+1) s t b j v) :
    Call (branch M N) i s (1+t) b j v := by
  obtain ⟨q,p,e⟩ := h
  have a := InputCursor.unchanged (M := branch M N) (p := 0)
    (q := (low m M.start).succ.succ) (m := .right) rfl x rfl
  exact ⟨_,join a (transfer (first M N) p),by simp [branch,ControlCase.agrees,guarded,sum,low,e]⟩

theorem one (M : Machine n a) (x : s i = .input true) (h : Call N (i+1) s t b j v) :
    Call (branch M N) i s (1+t) b j v := by
  obtain ⟨q,p,e⟩ := h
  have a := InputCursor.unchanged (M := branch M N) (p := 0)
    (q := (right n N.start).succ.succ) (m := .right) rfl x rfl
  exact ⟨_,join a (transfer (second M N) p),
    by simp [branch,ControlCase.agrees,guarded,sum,right,e,show ¬ n+q.val < n by omega]⟩

theorem blank (M : Machine n a) (N : Machine m a) (x : s i = .blank) :
    Call (branch M N) i s 1 false i s := by
  have h := InputCursor.unchanged (M := branch M N) (p := 0)
    (q := (0 : Fin (n+m+1)).succ) (m := .stay) rfl x rfl
  rw [Motion.offset,Int.add_zero] at h
  exact ⟨_,h,rfl⟩

end ATL.Complexity.BitDispatch
