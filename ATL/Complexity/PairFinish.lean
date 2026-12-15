import ATL.Complexity.PairRound

/-! Restore the ordinary input alphabet on the surviving vector.
The head stops just beyond its separator. -/
namespace ATL.Complexity.PairFinish
open Encoding RegionTape StackTravel StripCursor TickPath DecisionLink PairSweep PairRound

variable (f : Bool → Bool → Bool) (s : Tape 21)

theorem clean (w : Word) (xs ys : Strip) :
    Path (machine f) ⟨6,origin (marks w ++ ys),store s (xs ++ (marks w ++ ys))⟩ w.length
      ⟨6,origin ys,store s (xs ++ (raw w ++ ys))⟩ := by
  induction w generalizing xs with
  | nil => exact .refl _
  | cons b w ih =>
    let z := marks w ++ ys
    have a := CellSweep.changeCell (M := machine f) (p := 6) (q := 6)
      (m := .right) (y := .input b) rfl (point s xs z (tagged b)) (by cases b <;> rfl)
    rw [replace,show origin (tagged b :: z)+Motion.right.offset = origin z by
      simp [origin,Motion.offset]; omega] at a
    have h := ih (xs ++ [.input b])
    simp only [List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,Nat.add_comm]
    exact join a h

theorem finish (base : clear s) (d : Word) (xs : Strip) :
    let w := strip [] d [] (sep :: xs)
    Path (machine f) ⟨0,origin w,store s w⟩ (d.length+2)
      ⟨7,origin xs,store s (raw d ++ sep :: xs)⟩ := by
  have a := remove f s (marks d ++ sep :: xs) base sep 6 rfl
  have b := clean f s d [] (sep :: xs)
  have c := InputCursor.unchanged (M := machine f) (p := 6) (q := 7) (m := .right)
    rfl (point s (raw d) xs sep) rfl
  rw [show origin (sep :: xs)+Motion.right.offset = origin xs by
    simp [origin,Motion.offset]; omega] at c
  rw [show d.length+2 = 1+d.length+1 by omega]
  exact join (join a b) c

theorem loop (base : clear s) (a b d : Word) (xs : Strip) (eq : a.length = b.length) :
    let q := a.length+d.length
    let w := strip a d b (sep :: xs)
    Path (machine f) ⟨0,origin w,store s w⟩ (a.length*(2*q+3)+(q+2))
      ⟨7,origin xs,store s (raw (d ++ List.zipWith f a b) ++ sep :: xs)⟩ := by
  induction a generalizing b d with
  | nil =>
    have e : b = [] := by simpa using eq.symm
    subst b
    simpa using finish f s base d xs
  | cons u a ih =>
    cases b with
    | nil => simp at eq
    | cons v b =>
      have h := ih b (d ++ [f u v]) (by simpa using eq)
      have e : a.length+(d ++ [f u v]).length = a.length+1+d.length := by simp; omega
      dsimp only at h ⊢
      rw [e,List.append_assoc,List.singleton_append] at h
      rw [List.length_cons,Nat.succ_mul, Nat.add_right_comm (a.length * _) (2*(_+_+_)+3),
        Nat.add_comm _ (2*(a.length+1+d.length)+3)]
      exact join (PairRound.round f s base a d b (sep :: xs) u v) h

end ATL.Complexity.PairFinish
