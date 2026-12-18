import ATL.Complexity.ExactDelete

/-! Compact from right to left. At each step the suffix is binary,
so one deletion moves at most the original input length in each direction. -/
namespace ATL.Complexity.ExactPack
open ExactControl Encoding TapeView TapeSweep TickPath ExactOutput ExactReturn

def base : Strip21 := [.input false,.input true,.blank]

theorem keep (x : C) (ok : x ≠ .blank) (h : x ≠ hole) :
    machine.transition 18 x = ⟨18,.input (bit x),.left⟩ := by
  change (if x == .blank then (⟨24,x,.right⟩ : Cmd) else if x == hole then ⟨19,x,.right⟩
    else ⟨18,.input (bit x),.left⟩) = _
  simp [ok,h]

theorem run (w : Strip21) (r : Word) (n : Nat) (room : w.length+r.length ≤ n)
    (ok : .blank ∉ w) :
    ∃ t ≤ w.length*(2*n+3), Path machine
      (prev 18 (w ++ base) (raw 21 r ++ [.blank])) t
      (prev 18 base (raw 21 (pack w.reverse ++ r) ++ [.blank])) := by
  induction w generalizing r with
  | nil => exact ⟨0,Nat.zero_le _,.refl _⟩
  | cons x w ih =>
    rw [List.length_cons] at room
    simp only [List.mem_cons,not_or] at ok
    rw [List.length_cons,Nat.succ_mul,List.reverse_cons,cat,List.append_assoc]
    by_cases h : x = hole
    · subst x
      obtain ⟨t,le,path⟩ := ih r (by omega) ok.2
      have a := ExactDelete.remove (w ++ base) (by simp [base]) r
      exact ⟨_,by omega,join a path⟩
    · obtain ⟨t,le,path⟩ := ih (bit x :: r) (by rw [List.length_cons]; omega) ok.2
      have a := back (l := w ++ base) (raw 21 r ++ [.blank]) (by simp [base]) rfl
        (keep x (Ne.symm ok.1) h)
      have e : pack [x] = [bit x] := by simp [pack,takeBit,h]
      rw [e,List.singleton_append]
      exact ⟨_,by omega,join a path⟩

def done (w : Word) := view (27 : Q) [.blank,.blank,.blank] (raw 21 w ++ [.blank])

theorem finish (w : Strip21) (ok : .blank ∉ w) :
    ∃ t ≤ 1+w.length*(2*w.length+3)+5, Path machine (stop 17 w) t (done (pack w)) := by
  obtain ⟨t,le,p⟩ := run w.reverse [] w.length (by simp) (by simpa)
  rw [List.reverse_reverse,List.append_nil] at p
  rw [List.length_reverse] at le
  have a := back (l := w.reverse ++ base) [] (by simp [base]) (M := machine)
    (p := 17) (q := 18) (x := .blank) (y := .blank) rfl rfl
  have z : Path machine (prev 18 base (raw 21 (pack w) ++ [.blank])) 5 (done (pack w)) :=
    join (join (join (join (left _ _ rfl rfl) (left _ _ rfl rfl))
      (right _ _ rfl rfl)) (right _ _ rfl rfl)) (right _ _ rfl rfl)
  exact ⟨_,by omega,join (join a p) z⟩

end ATL.Complexity.ExactPack
