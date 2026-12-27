import ATL.Complexity.ImplicitForest

/-! A token spends at most twice its own binary length. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise.Syntax (K Q pos)
variable {k : Nat}

def entry (k n s : Nat) (w : Word) := pos .start w n s 0 (indexWidth k) 0

theorem Token.step {w r : Word} {d : Nat} (h : Token k w d r) (n s : Nat) :
    ∃ t, t + 2*r.length ≤ 2*w.length ∧
      scanner.runFrom (entry k (n+1) (s+1) w) t = entry k n (s+d) r := by
  suffices scanner.Path (entry k (n+1) (s+1) w) (2*w.length-2*r.length)
      (entry k n (s+d) r) by
    obtain ⟨t,l,e⟩ := this
    have := h.short
    exact ⟨_,by omega,e⟩
  let z := indexWidth k
  cases h with
  | atom i v r =>
    let u := putIndex i []
    have l : u.length = z := by simp [z,u,putIndex_length]
    have a := tag false false true (u ++ putHeader v r) n s 0 z 0 (.eat false) rfl rfl
    have b := eat u (putHeader v r) n s 0
    have c := restore (putHeader v r) n s 0 z
    rw [l,Nat.zero_add] at b
    rw [Nat.zero_add] at c
    have e : putIndex i (putHeader v r) = u ++ putHeader v r := by
      rw [show u = putIndex i [] from rfl,← putIndex_append,List.nil_append]
    rw [e]
    exact (((a.trans b).trans c).trans (action v r n s z)).mono
      (by simp only [List.length_cons,List.length_append,putHeader_length]; omega)
  | top r => exact (tag false false false r n s 0 z 0 .start rfl rfl).mono (by simp; omega)
  | neg r => exact (tag false true false r n s 0 z 1 .start rfl rfl).mono (by simp; omega)
  | conj r => exact (tag false true true r n s 0 z 2 .start rfl rfl).mono (by simp; omega)
  | disj r => exact (tag true false false r n s 0 z 2 .start rfl rfl).mono (by simp; omega)

end ATL.Complexity.Implicit.Reader
