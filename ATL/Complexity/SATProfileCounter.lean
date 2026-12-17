import ATL.Complexity.SATProfileCarry

/-! Physical increment and final overflow on a framed profile. -/
namespace ATL.Complexity.SATProfileCounter
open SATProfileStrip SATProfileStep SATProfileCarry TapeView TapeSweep TickPath DecisionLink

theorem partialField (w d : Nat) (lt : d < w) (l r : Strip) (ne : l ≠ []) :
    Path machine (view 1 l (sep :: (field w d ++ r))) (2*d+3)
      (prev (ret true) l (sep :: (field w (d+1) ++ r))) := by
  let z := bits false (w-(d+1)) ++ r
  have p := TapeView.right l (field w d ++ r) (M := machine)
    (p := 1) (q := 1) (x := sep) (y := sep) rfl rfl
  have eq : field w d ++ r = bits true d ++ .input false :: z := by
    rw [field,List.append_assoc,show w-d = (w-(d+1))+1 by omega]; rfl
  rw [eq] at p ⊢
  have q := erase d (sep :: l) (.input false :: z)
  have a := back (l := bits false d ++ sep :: l) z (by simp) (M := machine)
    (p := 1) (q := 2) (x := .input false) (y := .input true) rfl rfl
  have b := restore d (sep :: l) (.input true :: z) (by simp) 2 true rfl rfl
  have c := back (bits true d ++ .input true :: z) ne (M := machine)
    (p := 2) (q := ret true) (x := sep) (y := sep) rfl rfl
  have t := join (join (join (join p q) a) b) c
  rw [show field w (d+1) ++ r = bits true d ++ .input true :: z by
    rw [field,bits,List.replicate_succ',List.append_assoc,List.append_assoc]; rfl,
    show 2*d+3 = 1+d+1+d+1 by omega]
  exact t

theorem sweep (w : Nat) (ds : List Nat) (ok : ∀ d ∈ ds, d ≤ w) (l r : Strip) (ne : l ≠ []) :
    ∃ t ≤ 2*(ds.length*(w+1))+3,
      Path machine (view 1 l (body w ds ++ .blank :: r)) t
        (prev (ret (bump w ds).1) l (body w (bump w ds).2 ++ .blank :: r)) := by
  induction ds generalizing l with
  | nil =>
    have p := TapeView.right l (.blank :: r) (M := machine)
      (p := 1) (q := 1) (x := sep) (y := sep) rfl rfl
    have q := TapeView.left l r (M := machine) (z := sep)
      (p := 1) (q := 4) (x := .blank) (y := .blank) rfl rfl
    exact ⟨3,by simp,join (join p q) (back (.blank :: r) ne rfl rfl)⟩
  | cons d ds ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.length_cons,Nat.succ_mul ds.length,bump]
    by_cases h : d < w
    · rw [if_pos h]
      simp only [body,List.cons_append,List.append_assoc]
      exact ⟨_,by omega,partialField w d h l _ ne⟩
    · rw [if_neg h]
      have e : d = w := by omega
      subst d
      have f : field w w = bits true w := by simp [field,bits]
      have z : field w 0 = bits false w := by simp [field,bits]
      simp only [body,List.cons_append,List.append_assoc,f,z]
      let tail := body w ds ++ .blank :: r
      have p := TapeView.right l (bits true w ++ tail) (M := machine)
        (p := 1) (q := 1) (x := sep) (y := sep) rfl rfl
      obtain ⟨_,ht,q⟩ := ih ok.2 (bits false w ++ sep :: l) (by simp)
      exact ⟨_,by omega,join (join (join p (erase w _ tail)) q)
        (moveBack (bump w ds).1 w l _ ne)⟩

theorem call (l r : Strip) (w n i : Nat) (lt : i < (w+1)^n) :
    ∃ t ≤ 2*(n*(w+1))+5, Call machine l.length (frame l r w (code w n i)) t
      (decide (i+1 < (w+1)^n)) l.length (frame l r w (code w n (i+1))) := by
  have p := TapeView.right l (body w (code w n i) ++ .blank :: r) (M := machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  obtain ⟨_,ht,q⟩ := sweep w _ (fits w n i) (.blank :: l) r (by simp)
  rw [SATProfileStrip.length] at ht
  rw [SATProfileStep.next w n i lt] at q
  let b := decide (i+1 < (w+1)^n)
  have a := TapeView.stay l (body w (code w n (i+1)) ++ .blank :: r) (M := machine)
    (p := ret b) (q := halt b) (x := .blank) (y := .blank)
    (by cases b <;> rfl) (by cases b <;> rfl)
  exact ⟨_,by omega,halt b,join (join p q) a,by change machine.answer (halt b) = some b; cases b <;> rfl⟩

end ATL.Complexity.SATProfileCounter
