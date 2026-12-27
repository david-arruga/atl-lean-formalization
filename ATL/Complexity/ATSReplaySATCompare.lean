import ATL.Complexity.ATSReplaySATRestore

/-! Inspect a single tagged name, consuming at most its length from
the key stack. Equality requires simultaneous exhaustion. A proper
prefix in either direction is a mismatch. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack

theorem compare_name (l : Label) (w d z h x : Word) (e : Bool) (r k u : Word) :
    path (work (.compareTag l e) w r (token x ++ d) z h k u) (token x).length
      (work (.judge l (e && decide (x = k))) w ((token x).reverse ++ r) d z h
        (k.drop x.length) ((k.take x.length).reverse ++ u)) := by
  induction x generalizing e r k u with
  | nil =>
    cases k <;> exact single rfl (by intro j; cases j <;> rfl)
  | cons b x ih =>
    have p : path (work (.compareTag l e) w r (token (b :: x) ++ d) z h k u) 1
        (work (.compareBit l e) w (true :: r) (b :: (token x ++ d)) z h k u) :=
      single rfl (by intro j; cases j <;> rfl)
    simp only [token,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    cases k with
    | nil =>
      have m : path (work (.compareBit l e) w (true :: r) (b :: (token x ++ d)) z h [] u) 1
          (work (.compareTag l false) w (b :: true :: r) (token x ++ d) z h [] u) :=
        single rfl (by intro j; cases j <;> rfl)
      have t := (p.trans m).trans (ih false (b :: true :: r) [] u)
      simp only [List.cons_ne_nil,decide_false,Bool.and_false,List.drop_nil,List.take_nil,
        List.reverse_nil,List.nil_append,Bool.false_and] at t ⊢
      exact t.mono (by simp only [List.length_cons]; omega)
    | cons a k =>
      have m : path (work (.compareBit l e) w (true :: r) (b :: (token x ++ d)) z h (a :: k) u) 1
          (work (.compareTag l (e && (b == a))) w (b :: true :: r) (token x ++ d) z h k (a :: u)) :=
        single rfl (by intro j; cases j <;> rfl)
      have j : (e && decide (b :: x = a :: k)) = (e && (b == a) && decide (x = k)) := by
        cases b <;> cases a <;> simp
      simp only [j,List.length_cons,List.drop_succ_cons,List.take_succ_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ((p.trans m).trans (ih _ (b :: true :: r) k (a :: u))).mono
        (by omega)

end ATL.Complexity.ATSReplaySAT
