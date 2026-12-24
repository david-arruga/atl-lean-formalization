import ATL.Encoding.ArrivalCommonRadixDriver

/-! The directory's saved record is a stack of six delimited unary fields.
Only the four parameters used by the row routine need a second copy. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Driver
open Stack

def st (q : PC) (m a v : Word) (p k b w d r t : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    menu := m, player := a, dst := v, usedPlayer := unary p, right := unary k,
    size := unary b, width := unary w, left := unary d, bits := unary r, pending := unary t }⟩

def ready (m a : Word) (p k b w d r : Nat) := st .start m a [] p k b w d r 0

def record (a : Word) (p k b w d r : Nat) :=
  putHeader p (putHeader k (putHeader b (putHeader w (putHeader d (putHeader r a)))))

variable (m a v : Word) (p k b w d r i t : Nat)

theorem backlabels :
    Local.run prog (t+1) (st .backlabels m (false::a) [] i k b w 0 0 t) =
      wrap a (PrefixRun.st .read m [] [] [] (i+t) k b w) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega]
    exact ih (i+1)

theorem storelabels :
    Local.run prog (p+1) (st .labels m (putHeader i a) [] p k b w 0 0 t) =
      st .backlabels m (false :: putHeader (i+p) a) [] 0 k b w 0 0 (t+p) := by
  induction p generalizing i t with
  | zero => rfl
  | succ p ih =>
    rw [show i+p.succ = i+1+p by omega,show t+p.succ = t+1+p by omega]
    exact ih (i+1) (t+1)

theorem backcount :
    Local.run prog (t+1) (st .backcount m a [] p i b w 0 0 t) =
      st .labels m a [] p (i+t) b w 0 0 0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega]
    exact ih (i+1)

theorem storecount :
    Local.run prog (k+1) (st .count m (putHeader i a) [] p k b w 0 0 t) =
      st .backcount m (false :: putHeader (i+k) a) [] p 0 b w 0 0 (t+k) := by
  induction k generalizing i t with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i+1+k by omega,show t+k.succ = t+1+k by omega]
    exact ih (i+1) (t+1)

theorem backbase :
    Local.run prog (t+1) (st .backbase m a [] p k i w 0 0 t) =
      st .count m a [] p k (i+t) w 0 0 0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega]
    exact ih (i+1)

theorem storebase :
    Local.run prog (b+1) (st .base m (putHeader i a) [] p k b w 0 0 t) =
      st .backbase m (false :: putHeader (i+b) a) [] p k 0 w 0 0 (t+b) := by
  induction b generalizing i t with
  | zero => rfl
  | succ b ih =>
    rw [show i+b.succ = i+1+b by omega,show t+b.succ = t+1+b by omega]
    exact ih (i+1) (t+1)

theorem backaddr :
    Local.run prog (t+1) (st .backaddr m a [] p k b i 0 0 t) =
      st .base m a [] p k b (i+t) 0 0 0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega]
    exact ih (i+1)

theorem storeaddr :
    Local.run prog (w+1) (st .addr m (putHeader i a) [] p k b w 0 0 t) =
      st .backaddr m (false :: putHeader (i+w) a) [] p k b 0 0 0 (t+w) := by
  induction w generalizing i t with
  | zero => rfl
  | succ w ih =>
    rw [show i+w.succ = i+1+w by omega,show t+w.succ = t+1+w by omega]
    exact ih (i+1) (t+1)

theorem storedest :
    Local.run prog (d+1) (st .dest m (putHeader i a) [] p k b w d 0 0) =
      st .addr m (false :: putHeader (i+d) a) [] p k b w 0 0 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i+d.succ = i+1+d by omega]
    exact ih (i+1)

theorem storerows :
    Local.run prog (r+1) (st .rows m (putHeader i a) [] p k b w d r 0) =
      st .dest m (false :: putHeader (i+r) a) [] p k b w d 0 0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [show i+r.succ = i+1+r by omega]
    exact ih (i+1)

theorem fetchlabels :
    Local.run prog (p+1) (st .getlabels m (putHeader p a) v i 0 0 0 0 0 0) =
      st .getcount m a v (i+p) 0 0 0 0 0 0 := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    rw [show i+p.succ = i+1+p by omega]
    exact ih (i+1)

theorem fetchcount :
    Local.run prog (k+1) (st .getcount m (putHeader k a) v p i 0 0 0 0 0) =
      st .getbase m a v p (i+k) 0 0 0 0 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i+1+k by omega]
    exact ih (i+1)

theorem fetchbase :
    Local.run prog (b+1) (st .getbase m (putHeader b a) v p k i 0 0 0 0) =
      st .getaddr m a v p k (i+b) 0 0 0 0 := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    rw [show i+b.succ = i+1+b by omega]
    exact ih (i+1)

theorem fetchaddr :
    Local.run prog (w+1) (st .getaddr m (putHeader w a) v p k b i 0 0 0) =
      st .getdest m a v p k b (i+w) 0 0 0 := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [show i+w.succ = i+1+w by omega]
    exact ih (i+1)

theorem fetchdest :
    Local.run prog (d+1) (st .getdest m (putHeader d a) v p k b w i 0 0) =
      st .getrows m a v p k b w (i+d) 0 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i+d.succ = i+1+d by omega]
    exact ih (i+1)

theorem fetchrows :
    Local.run prog (r+1) (st .getrows m (putHeader r a) v p k b w d i 0) =
      st .send m a v p k b w d (i+r) 0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [show i+r.succ = i+1+r by omega]
    exact ih (i+1)

end ATL.Encoding.Listed.Forward.Common.Restricted.Driver
