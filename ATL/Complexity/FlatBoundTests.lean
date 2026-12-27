import ATL.Complexity.FlatPathTests

/-! A polynomial witness-time loop with a strictly earlier universal guard loop. Both signs feed the same loops. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable (R : Bool) {X : Type} {C : Context X} {d q b i : X → Nat} {w u x y z : X → Word}

def polar (s : Bool) (P : Prop) := if s then ¬P else P

theorem signTest (s : Bool) {P : X → Prop} (h : Test C P) : Test C (fun l => polar s (P l)) := by
  cases s
  · exact h
  · exact h.neg

theorem timeTest (s : Bool) (p : Num C q) (n : Num C b) (e : Emit C z) (t : Emit C u) (g : Emit C w) :
    Test C (fun l => shortBefore (b l)
      (fun j => polar s (readAt (q l) (b l) (z l) (u l) j))
      (fun j => polar s (readAt (q l) (b l) (z l) (w l) j))) := by
  unfold shortBefore
  apply Test.someIndex n
  apply (signTest s (atTest (lift n p) (lift n n) (lift n e) (lift n g) (index n))).both
  have m := lift n n
  apply Test.all m
  have l := (Test.bit (lt (index m) (lift m (index n)))).iff
    (q:=fun j => j.2.val < j.1.2.val) (by intro; simp)
  exact l.implies (signTest s (atTest (lift m (lift n p)) (lift m m)
    (lift m (lift n e)) (lift m (lift n t)) (index m)))

theorem globalTest (p : Num C q) (n : Num C b) (e : Emit C z) (t : Emit C u) :
    Test C (fun l => ¬ shortBefore (b l) (fun _ => True)
      (fun j => ¬ readAt (q l) (b l) (z l) (u l) j)) := by
  have h : Test C (fun l => ∀ j : Fin (b l), readAt (q l) (b l) (z l) (u l) j.val) := by
    apply Test.all n
    exact atTest (lift n p) (lift n n) (lift n e) (lift n t) (index n)
  exact h.iff (by intro; simp [shortBefore])

end ATL.Complexity.FlatSAT.Temporal
