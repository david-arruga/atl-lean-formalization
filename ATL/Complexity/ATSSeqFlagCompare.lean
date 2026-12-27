import ATL.Complexity.ATSSeqFlagState

/-! Equality for deterministic transitions, and both kinds of
challenger action. A non-earlier request refers to clause zero. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT
variable {X : Type} {C : Context X} {m n p : X → Nat}
  {g : (x : X) → Instance (m x) (n x) (p x)} {s t : Point n p} {r : Coord p}

theorem cmp {i j : Coord p} (u : Paid C i) (v : Paid C j) :
    Bit C (fun x => i x == j x) := finEqual (i:=i) (j:=j) u v

theorem same (a : Named C s) (b : Named C t) :
    Bit C (fun x => decide (s x = t x)) := by
  classical
  cases a <;> cases b <;> try exact letter C false
  case pat.pat a i b ha hi d j c hd hj =>
    have e (x : X) : decide (State.pattern (a x) (i x) b = .pattern (d x) (j x) c) =
        ((a x == d x) && ((i x == j x) && decide (b = c))) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [e]
    exact gate (· && ·) (cmp ha hd) (gate (· && ·) (cmp hi hj) (letter C _))
  all_goals
    rename_i r hr u hu
    first
    | have e (x : X) : decide (State.negative (n:=n x) (r x) = .negative (u x)) =
          (r x == u x) := by apply Bool.eq_iff_iff.mpr; simp
      simp only [e]
      exact cmp hr hu
    | have e (x : X) : decide (State.middle (n:=n x) (r x) = .middle (u x)) =
          (r x == u x) := by apply Bool.eq_iff_iff.mpr; simp
      simp only [e]
      exact cmp hr hu
    | have e (x : X) : decide (State.root (n:=n x) (r x) = .root (u x)) =
          (r x == u x) := by apply Bool.eq_iff_iff.mpr; simp
      simp only [e]
      exact cmp hr hu

theorem challenge {j : Coord n} (u : Paid C r) (v : Paid C j) (b : Named C t) :
    Bit C (fun x => challenger (r x) (.inl (j x)) (t x)) := by
  cases b with
  | pat s i c hs hi => exact gate (· && ·) (cmp hs u) (cmp hi v)
  | _ => exact letter C false

theorem ask {j : Coord p} (u : Paid C j) (b : Named C t) :
    Bit C (fun x => challenger (r x) (.inr (j x)) (t x)) := by
  cases b with
  | root s hs | neg s hs => exact cmp hs u
  | _ => exact letter C false

theorem history {j : Coord p} (u : Paid C r) (v : Paid C j) (b : Named C t) :
    Bit C (fun x => challenger (r x) (test (g x) (r x) (.inr (j x))) (t x)) := by
  have z : Paid C (p:=n) (fun x => ⟨0,(g x).positive⟩) := constant C 0
  have h := mux (lt v u) (ask (r:=r) v b) (challenge u z b)
  refine Eq.mp (congrArg (Bit C) ?_) h
  funext x
  simp only [test,decide_eq_true_eq]
  split <;> rfl

end ATL.Complexity.ATSRetained.Family.Level
