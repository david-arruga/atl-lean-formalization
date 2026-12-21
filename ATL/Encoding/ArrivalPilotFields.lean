import ATL.Encoding.ArrivalPilotControl

/-! The first two unary fields pass straight to the output stack.
The state count will be serialized only after the expanded size. -/
namespace ATL.Encoding.Listed.Forward.Pilot
open MenuControl
variable (i o : Word) (k p n a : Nat)

theorem players :
    Local.run prog (a+1) (st .players (putHeader a i) [] o k 0 0 0 0 0) =
      st .atoms i [] (push (putHeader a []) o) (k+a) 0 0 0 0 0 := by
  induction a generalizing o k with
  | zero => rfl
  | succ a ih =>
    rw [putHeader,Local.run]
    change Local.run prog (a+1) (st .players (putHeader a i) [] (true::o) (k+1) 0 0 0 0 0) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,show k+1+a = k+(a+1) by omega]

theorem atoms :
    Local.run prog (a+1) (st .atoms (putHeader a i) [] o k p 0 0 0 0) =
      st .states i [] (push (putHeader a []) o) k (p+a) 0 0 0 0 := by
  induction a generalizing o p with
  | zero => rfl
  | succ a ih =>
    rw [putHeader,Local.run]
    change Local.run prog (a+1) (st .atoms (putHeader a i) [] (true::o) k (p+1) 0 0 0 0) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,show p+1+a = p+(a+1) by omega]

theorem states :
    Local.run prog (a+1) (st .states (putHeader a i) [] o k p n 0 0 0) =
      st (.width .skip) i [] o k p (n+a) 0 0 0 := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
    rw [show n+a.succ = n+1+a by omega]
    exact ih (n+1)

theorem width (h : 0 < n) :
    Local.run prog (Gauge.widthTime n+1) (st (.width .skip) i [] o k p n 0 0 0) =
      st .point i [] o k p n (indexWidth n) 0 0 := by
  let f := (st (.width .skip) i [] o k p n 0 0 0).data
  change Local.run prog _ (gauge (Gauge.loadWidth f n)) = _
  rw [Local.add _ (Gauge.widthTime _),Local.segment _ _ _ gauge_step
    (Gauge.width .source _ _ h (by decide))]
  rfl

end ATL.Encoding.Listed.Forward.Pilot
