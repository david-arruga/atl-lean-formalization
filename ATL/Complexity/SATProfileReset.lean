import ATL.Complexity.SATProfileCounter

/-! Clear any profile on an existing field layout. The same sweep
initializes the counter and erases a partially visited profile. -/
namespace ATL.Complexity.SATProfileReset
open SATProfileStrip TapeView TapeSweep TickPath DecisionLink

def clear : Symbol 1 → Symbol 1
  | .input _ => .input false
  | z => z

def machine : Machine 4 1 where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z := match q.val,z with
    | 0,_ => ⟨1,z,.right⟩
    | 1,.blank => ⟨2,z,.left⟩
    | 1,_ => ⟨1,clear z,.right⟩
    | _,.blank => ⟨3,z,.stay⟩
    | _,_ => ⟨2,z,.left⟩

theorem internal (w : Nat) (ds : List Nat) : Symbol.blank ∉ body w ds := by
  induction ds with
  | nil => simp [body,sep]
  | cons d ds ih => simp [body,sep,field,bits,List.mem_replicate,ih]

theorem layout (w : Nat) (ds : List Nat) (ok : ∀ d ∈ ds, d ≤ w) :
    (body w ds).map clear = body w (List.replicate ds.length 0) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at ok
    have e : (field w d).map clear = field w 0 := by
      simp only [field,bits,List.map_append,List.map_replicate,clear,List.replicate_zero,
        List.nil_append,Nat.sub_zero]
      rw [List.replicate_append_replicate,Nat.add_sub_of_le ok.1]
    simp only [body,List.map_cons,List.map_append,e,ih ok.2,List.length_cons,List.replicate_succ]
    rfl

theorem sweep (s l r : Strip) (ok : Symbol.blank ∉ s) (ne : l ≠ []) :
    Path machine (view 1 l (s ++ .blank :: r)) (2*s.length+1)
      (prev 2 l (s.map clear ++ .blank :: r)) := by
  induction s generalizing l with
  | nil => exact back r ne rfl rfl
  | cons z s ih =>
    simp only [List.mem_cons,not_or] at ok
    have p := TapeView.right l (s ++ .blank :: r) (M := machine)
      (p := 1) (q := 1) (x := z) (y := clear z) rfl (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    have q := back (s.map clear ++ .blank :: r) ne (M := machine)
      (p := 2) (q := 2) (x := clear z) (y := clear z) rfl
      (by cases z <;> first | rfl | exact (ok.1 rfl).elim)
    rw [List.length_cons,show 2*(s.length+1)+1 = 1+(2*s.length+1)+1 by omega]
    exact join (join p (ih _ ok.2 (by simp))) q

theorem call (l r : Strip) (w n i : Nat) :
    Call machine l.length (frame l r w (code w n i)) (2*(n*(w+1))+5)
      true l.length (frame l r w (code w n 0)) := by
  have p := TapeView.right l (body w (code w n i) ++ .blank :: r) (M := machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have q := sweep _ (.blank :: l) r (internal w (code w n i)) (by simp)
  rw [width,layout _ _ (fits w n i),SATProfileStrip.length,← zero] at q
  have a := TapeView.stay l (body w (code w n 0) ++ .blank :: r) (M := machine)
    (p := 2) (q := 3) (x := .blank) (y := .blank) rfl rfl
  rw [show 2*(n*(w+1))+5 = 1+(2*(n*(w+1)+1)+1)+1 by omega]
  exact ⟨3,join (join p q) a,rfl⟩

end ATL.Complexity.SATProfileReset
