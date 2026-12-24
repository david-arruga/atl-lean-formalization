import ATL.Encoding.ArrivalCommonRadixRaw

/-! The header parser also returns fields needed by other writers.
Discard these explicitly. The initial base and row count are both
copies of the restored state count. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Extract
open Stack MenuControl

def clean (q : PC) (m l o : Word) (k p n d b a : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := m, left := l, out := o, player := unary k, usedPlayer := unary p,
    bits := unary b, menu := unary n, width := unary d, dst := unary a }⟩

variable (m l o : Word) (k p n d b a : Nat)

theorem point :
    Local.run prog (l.length+1) (clean .point m l o k p n d b a) =
      clean .pair m [] o k p n d b a := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem pair :
    Local.run prog (o.length+1) (clean .pair m [] o k p n d b a) =
      clean .states m [] [] k p n d b a := by
  induction o with
  | nil => rfl
  | cons x o ih => exact ih

theorem states :
    Local.run prog (b+1) (clean .states m [] [] k p n d b a) =
      clean .duplicate m [] [] k p n d 0 a := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

theorem duplicate :
    Local.run prog (a+1) (clean .duplicate m [] [] k p n d 0 a) =
      census (Census.boot m p k n d) := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

def cleanTime := 1 + ((d+1) + (((k+1)+(p+1)+1) + ((n+1) + (d+1))))

theorem cleared (h : l.length = d) :
    Local.run prog (cleanTime k p n d)
      (header (Pilot.st .done m (push l []) (push (Pilot.pair k p) []) k p n d 0 d)) =
      census (Census.boot m p k n d) := by
  have g := point m (push l []) (push (Pilot.pair k p) []) k p n d n d
  have e := pair m (push (Pilot.pair k p) []) k p n d n d
  simp only [push,List.append_nil,List.length_reverse,h] at g
  simp only [push,List.append_nil,List.length_reverse,Pilot.pair,List.length_append,putHeader_length,List.length_nil,Nat.add_zero] at e
  rw [cleanTime,Local.add prog 1]
  simp only [push,List.append_nil]
  change Local.run prog _
    (clean .point m l.reverse (Pilot.pair k p).reverse k p n d n d) = _
  rw [Local.add,g,Local.add,Pilot.pair,e,Local.add,states,duplicate]

def init (q : PC) (m : Word) (k p n d w b a : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := m, player := unary k, usedPlayer := unary p, menu := unary n,
    width := unary d, hits := unary w, bits := unary b, size := unary a }⟩

variable (w : Nat)

theorem erase :
    Local.run prog (b+1) (init .erase m k p n d w b 0) = init .seed m k p n d w 0 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

theorem seed :
    Local.run prog (n+1) (init .seed m k p n d w a a) =
      directory (Driver.ready m [] p k (a+n) w d (a+n)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show a+n.succ = a+1+n by omega]
    exact ih (a+1)

def frame (m : Word) (k p n d b : Nat) := Prime.upper (Census.done m p k n d b).data

theorem launch (pos : 0 < b) :
    Local.run prog (Gauge.widthTime b + (1 + ((b+1)+(n+1))))
      (width (Gauge.loadWidth (frame m k p n d b) b)) =
      directory (Driver.ready m [] p k n (indexWidth b) d n) := by
  rw [Local.add,Local.segment _ _ width widthStep (Gauge.width .source _ b pos (by decide)),
    Local.add prog 1]
  change Local.run prog _ (init .erase m k p n d (indexWidth b) b 0) = _
  rw [Local.add,erase,seed,Nat.zero_add]

end ATL.Encoding.Listed.Forward.Common.Restricted.Extract
