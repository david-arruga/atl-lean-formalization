import ATL.Complexity.ATSPromiseSkip

/-! Local path bounds for count fields and fixed-width scans.
The spare counter can be reused between the labels and addresses. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSPrintIndex
set_option maxHeartbeats 800000

theorem size (s : Q) (w : Word) (r p k a d z t b m : Nat) :
    (scanner s).Path (pos .size (putHeader m w) r p k a d z t b) (m+1)
      (pos .dest w r p k a (d+m) z t b) := by
  induction m generalizing d with
  | zero => exact .step (congrArg (State.mk Q.dest) (by funext i; cases i <;> rfl))
  | succ m ih =>
    have u : (scanner s).Path (pos .size (putHeader (m+1) w) r p k a d z t b) 1
        (pos .size (putHeader m w) r p k a (d+1) z t b) :=
      .step (congrArg (State.mk Q.size) (by funext i; cases i <;> rfl))
    rw [show d+m.succ = d+1+m by omega]
    exact (u.trans (ih _)).mono (by omega)

theorem count (s : Q) (w : Word) (r p k a d z t b m : Nat) :
    (scanner s).Path (pos .count (putHeader m w) r p k a d z t b) (m+1)
      (pos .actions w r p k (a+m) d z t b) := by
  induction m generalizing a with
  | zero => exact .step (congrArg (State.mk Q.actions) (by funext i; cases i <;> rfl))
  | succ m ih =>
    have u : (scanner s).Path (pos .count (putHeader (m+1) w) r p k a d z t b) 1
        (pos .count (putHeader m w) r p k (a+1) d z t b) :=
      .step (congrArg (State.mk Q.count) (by funext i; cases i <;> rfl))
    rw [show a+m.succ = a+1+m by omega]
    exact (u.trans (ih _)).mono (by omega)

theorem back (s : Q) (w : Word) (r p k a d z t b : Nat) :
    (scanner s).Path (pos .back w r p k a d z t b) (t+1)
      (pos .dest w r p k a d (z+t) 0 b) := by
  induction t generalizing z with
  | zero => exact .step (congrArg (State.mk Q.dest) (by funext i; cases i <;> rfl))
  | succ t ih =>
    have u : (scanner s).Path (pos .back w r p k a d z (t+1) b) 1
        (pos .back w r p k a d (z+1) t b) :=
      .step (congrArg (State.mk Q.back) (by funext i; cases i <;> rfl))
    rw [show z+t.succ = z+1+t by omega]
    exact (u.trans (ih _)).mono (by omega)

theorem reset (s : Q) (w : Word) (r p k a d z t b : Nat) :
    (scanner s).Path (pos .reset w r p k a d z t b) (t+1)
      (pos .menus w r (p+t) k a d z 0 b) := by
  induction t generalizing p with
  | zero => exact .step (congrArg (State.mk Q.menus) (by funext i; cases i <;> rfl))
  | succ t ih =>
    have u : (scanner s).Path (pos .reset w r p k a d z (t+1) b) 1
        (pos .reset w r (p+1) k a d z t b) :=
      .step (congrArg (State.mk Q.reset) (by funext i; cases i <;> rfl))
    rw [show p+t.succ = p+1+t by omega]
    exact (u.trans (ih _)).mono (by omega)

theorem rewind (s : Q) (w : Word) (r p k a d z t b : Nat) :
    (scanner s).Path (pos .rewind w r p k a d z t b) (b+1)
      (pos .rows w r p (k+b) a d z t 0) := by
  induction b generalizing k with
  | zero => exact .step (congrArg (State.mk Q.rows) (by funext i; cases i <;> rfl))
  | succ b ih =>
    have u : (scanner s).Path (pos .rewind w r p k a d z t (b+1)) 1
        (pos .rewind w r p (k+1) a d z t b) :=
      .step (congrArg (State.mk Q.rewind) (by funext i; cases i <;> rfl))
    rw [show k+b.succ = k+1+b by omega]
    exact (u.trans (ih _)).mono (by omega)

theorem bits (s : Q) (u w : Word) (r p k a d t b : Nat) :
    (scanner s).Path (pos .bits (u ++ w) r p k a d u.length t b) (u.length+1)
      (pos .back w r p k a d 0 (t+u.length) b) := by
  induction u generalizing t with
  | nil => exact .step (congrArg (State.mk Q.back) (by funext i; cases i <;> rfl))
  | cons v u ih =>
    have e : (scanner s).Path (pos .bits ((v::u) ++ w) r p k a d (v::u).length t b) 1
        (pos .bits (u ++ w) r p k a d u.length (t+1) b) :=
      .step (congrArg (State.mk Q.bits) (by funext i; cases i <;> rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (e.trans (ih _)).mono (by omega)

theorem labels (s : Q) (u w : Word) (r k a d z t b : Nat) :
    (scanner s).Path (pos .labels (u ++ w) r u.length k a d z t b) (u.length+1)
      (pos .reset w r 0 k a d z (t+u.length) b) := by
  induction u generalizing t with
  | nil => exact .step (congrArg (State.mk Q.reset) (by funext i; cases i <;> rfl))
  | cons v u ih =>
    have e : (scanner s).Path (pos .labels ((v::u) ++ w) r (v::u).length k a d z t b) 1
        (pos .labels (u ++ w) r u.length k a d z (t+1) b) :=
      .step (congrArg (State.mk Q.labels) (by funext i; cases i <;> rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (e.trans (ih _)).mono (by omega)

end ATL.Complexity.ATSPromise.Skip
