import ATL.Encoding.ArrivalCommonPlainMinimum

/-! A stack occupies cells one through L. On a blank tape the head
cannot write cell L before the (L+1)-st transition. This contrasts with
the return-to-zero calculation for an ordinary tape. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open Physical LinearOutput

theorem reach {n : Nat} {y : Physical.Tape} (h : Travel (place []) n y)
    (j : Int) (used : y.cells j ≠ none) : j < n := by
  induction h with
  | refl => exact (used rfl).elim
  | @push n y h c ih =>
    by_cases e : j = y.head
    · have a := h.limits.1
      omega
    · simp only [move,if_neg e] at used
      have := ih used
      omega

theorem stack_floor {w : Word} {n : Nat} (h : Travel (place []) n (place w))
    (pos : 0 < w.length) : w.length+1 ≤ n := by
  have a : (place w).cells (place w).head ≠ none := by
    change Physical.scan (place w) ≠ none
    rw [top]
    cases w <;> simp_all
  have d := reach h _ a
  change (w.length : Int) < n at d
  omega

def above (w : Word) := move (place w) ⟨Physical.scan (place w),.right⟩

theorem rise (w : Word) : Travel (place []) (w.length+1) (above w) := by
  induction w with
  | nil => exact Travel.refl.push _
  | cons b w ih =>
    have e : move (above w) ⟨some b,.right⟩ = above (b::w) := by
      have z : move (above w) ⟨some b,.stay⟩ = place (b::w) := Physical.push b w
      unfold above at *
      conv => rhs; rw [← z]
      simp only [move,Physical.scan,Complexity.Motion.offset,Int.add_zero,if_true]
      congr 1
      funext j
      by_cases e : j = (place w).head + 1 <;> simp [e]
    rw [List.length_cons,← e]
    exact ih.push _

theorem attainable (w : Word) : Travel (place []) (w.length+1) (place w) := by
  cases w with
  | nil =>
    have h := (Travel.refl (x := place [])).push ⟨Physical.scan (place []),.stay⟩
    rwa [stay] at h
  | cons b w =>
    have h := (rise w).push ⟨some b,.stay⟩
    unfold above at h
    rwa [Physical.push] at h

theorem stage_floor {g : Bare.Game} {w : Word} {n : Nat}
    (ok : Plain g w) (h : Travel (place []) n (place w)) :
    (Bare.encode (Bare.table g)).length + 1 ≤ n := by
  have e := plain_minimum ok
  have pos : 0 < w.length := by rw [Writer.length] at e; omega
  exact Nat.le_trans (Nat.add_le_add_right e 1) (stack_floor h pos)

end ATL.Encoding.Listed.Forward.Common.Savings
