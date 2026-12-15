import ATL.Complexity.BankCopy

/-! The return tag may denote a bit or the right blank. Counted
units are disjoint from all four temporary tag values. -/
namespace ATL.Complexity.BankFill
open Encoding Block TickPath TapeView TapeSweep BankView BankCopy

def tagged : Word → Strip
  | [] => [tag .blank]
  | b :: w => tag (.input b) :: suffix w

variable (e : P)

theorem home (n : Nat) (u w : Word) :
    Path (machine e) (view 0 (leftPart (n+1) 0 u) (suffix w)) (1+u.length+1)
      (view e (blanks (n+1)) (raw 9 u ++ tagged w)) := by
  have a : Path (machine e) (view 0 (leftPart (n+1) 0 u) (suffix w)) 1
      (prev 1 (leftPart (n+1) 0 u) (tagged w)) := by
    cases w <;> exact back _ (by simp [leftPart,blanks_succ]) rfl rfl
  have b := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := blanks (n+1))
    (tagged w) (by simp [blanks_succ]) (M := machine e) (p := 1) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b
  rw [blanks_succ] at b ⊢
  exact join (join a b) (right _ _ rfl rfl)

theorem advance (n j : Nat) (u g w : Word) :
    Path (machine e) (view 6 (leftPart n j u) (raw 9 g ++ tagged w)) (g.length+1)
      (view 7 (leftPart n j (u ++ g)) (suffix w)) := by
  have a := forward g Symbol.input Symbol.input (leftPart n j u) (tagged w)
    (M := machine e) (p := 6) rfl (by intro; rfl)
  rw [List.map_reverse] at a
  rw [show leftPart n j (u ++ g) = (raw 9 g).reverse ++ leftPart n j u by
    simp [leftPart,raw]]
  refine join a ?_
  cases w with
  | nil => exact stay _ _ rfl rfl
  | cons b w => cases b <;> exact stay _ _ rfl rfl

theorem loop (d j : Nat) (u : Word) (r : Strip) :
    ∃ t ≤ d*(2*(u.length+d+j+d)+3),
      Path (machine e) (view 4 (leftPart (d+1) j u) (raw 9 (WidthReturn.plain d) ++ r)) t
        (view 4 (leftPart 1 (j+d) (u ++ WidthReturn.plain d)) r) := by
  induction d generalizing j u with
  | zero => simp [WidthReturn.plain,raw]; exact .refl _
  | succ d ih =>
    obtain ⟨t,le,p⟩ := ih (j+1) (u ++ [true])
    have a := round e (d+1) j u (raw 9 (WidthReturn.plain d) ++ r)
    rw [show j+1+d = j+(d+1) by omega,List.append_assoc,List.singleton_append] at p
    rw [show WidthReturn.plain (d+1) = true :: WidthReturn.plain d from List.replicate_succ]
    refine ⟨_,?_,join a p⟩
    rw [List.length_append,List.length_singleton] at le
    rw [Nat.succ_mul d]
    have b := Nat.mul_le_mul_left d (show 2*(u.length+1+d+(j+1)+d)+3 ≤
      2*(u.length+(d+1)+j+(d+1))+3 by omega)
    omega

end ATL.Complexity.BankFill
