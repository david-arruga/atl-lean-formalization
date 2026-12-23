import ATL.Encoding.ArrivalCommonOrder

/-! Decode the four positive unary headers, duplicating every bit on
the reverse output. The two width computations each restore their count.
The state count and its width move to separate tapes before the key call. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer
open Stack

def st (q : PC) (s o : Word) (k p m w u v t a : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := s, out := o, player := unary k, usedPlayer := unary p,
    menu := unary m, width := unary w, bits := unary u, size := unary v,
    spent := unary t, dst := unary a }⟩

def boot (s : Word) := st .players s [] 0 0 0 0 0 0 0 0

def hdr (n : Nat) := putHeader n []

theorem players (s o : Word) (n i : Nat) :
    Local.run prog (n+1) (st .players (putHeader n s) o i 0 0 0 0 0 0 0) =
      st .labels s ((hdr n).reverse ++ o) (i+n) 0 0 0 0 0 0 0 := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih =>
    rw [Local.run,show hdr (n+1) = true::hdr n by rfl,List.reverse_cons,
      List.append_assoc,show i+(n+1) = i+1+n by omega]
    exact ih (true::o) (i+1)

theorem labels (s o : Word) (k n i : Nat) :
    Local.run prog (n+1) (st .labels (putHeader n s) o k i 0 0 0 0 0 0) =
      st .states s ((hdr n).reverse ++ o) k (i+n) 0 0 0 0 0 0 := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih =>
    rw [Local.run,show hdr (n+1) = true::hdr n by rfl,List.reverse_cons,
      List.append_assoc,show i+(n+1) = i+1+n by omega]
    exact ih (true::o) (i+1)

theorem count (f : Bool) (s o : Word) (k p n i u v : Nat) :
    Local.run prog (n+1)
      (st (if f then .states else .keys) (putHeader n s) o k p i 0 u v 0 0) =
      st (.gauge f .skip) s ((hdr n).reverse ++ o) k p (i+n) 0 u v 0 0 := by
  induction n generalizing i o with
  | zero => cases f <;> rfl
  | succ n ih =>
    rw [Local.run,show hdr (n+1) = true::hdr n by rfl,List.reverse_cons,
      List.append_assoc,show i+(n+1) = i+1+n by omega]
    cases f <;> exact ih (true::o) (i+1)

def liftGauge (f : Bool) (x : Local.State Gauge.PC) : Local.State PC :=
  ⟨.gauge f x.pc,x.data⟩

theorem gauge_step (f : Bool) (x : Local.State Gauge.PC)
    (h : (Gauge.prog .source).final x.pc = false) :
    Local.step prog (liftGauge f x) = liftGauge f (Local.step (Gauge.prog .source) x) := by
  simp only [Local.step,liftGauge,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem gauge (f : Bool) (s o : Word) (k p n u v : Nat) (pos : 0 < n) :
    Local.run prog (Gauge.widthTime n + 1) (st (.gauge f .skip) s o k p n 0 u v 0 0) =
      st (if f then .saveCount else .point) s o k p n (indexWidth n) u v 0 0 := by
  let d := (st .states s o k p n 0 u v 0 0).data
  have g := Local.segment (Gauge.prog .source) prog (liftGauge f) (gauge_step f)
    (Gauge.width .source d n pos (by decide))
  rw [Local.add]
  change Local.run prog 1
    (Local.run prog _ (liftGauge f (Gauge.loadWidth d n))) = _
  rw [g]
  rfl

theorem saveCount (s o : Word) (k p n w i : Nat) :
    Local.run prog (n+1) (st .saveCount s o k p n w i 0 0 0) =
      st .saveWidth s o k p 0 w (i+n) 0 0 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Local.run,show i+(n+1) = i+1+n by omega]
    exact ih (i+1)

theorem saveWidth (s o : Word) (k p n u i : Nat) :
    Local.run prog (n+1) (st .saveWidth s o k p 0 n u i 0 0) =
      st .keys s o k p 0 0 u (i+n) 0 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Local.run,show i+(n+1) = i+1+n by omega]
    exact ih (i+1)

def headers (k p u q : Nat) := hdr k ++ hdr p ++ hdr u ++ hdr q

def headCost (k p u q : Nat) :=
  (k+1) + ((p+1) + ((u+1) + ((Gauge.widthTime u+1) + ((u+1) +
    ((indexWidth u+1) + ((q+1) + (Gauge.widthTime q+1)))))))

theorem header (s : Word) (k p u q : Nat) (hu : 0 < u) (hq : 0 < q) :
    Local.run prog (headCost k p u q) (boot (headers k p u q ++ s)) =
      st .point s (headers k p u q).reverse k p q (indexWidth q) u (indexWidth u) 0 0 := by
  simp only [boot,headers,hdr,← putHeader_append,List.nil_append]
  have c := count true
  have e := count false
  have g := gauge true
  have f := gauge false
  simp only [if_true,Bool.false_eq_true,if_false] at c e g f
  rw [headCost,Local.add,players,Nat.zero_add,Local.add,labels,Nat.zero_add,Local.add,
    c,Nat.zero_add,Local.add,g _ _ _ _ _ _ _ hu,Local.add,saveCount,
    Nat.zero_add,Local.add,saveWidth,Nat.zero_add,Local.add,e,Nat.zero_add,
    f _ _ _ _ _ _ _ hq]
  simp only [hdr,← List.reverse_append,List.append_nil,← putHeader_append,List.nil_append]

end ATL.Encoding.Listed.Forward.Common.Writer
