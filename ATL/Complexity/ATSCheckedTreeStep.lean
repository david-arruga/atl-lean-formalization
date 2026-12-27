import ATL.Complexity.ATSCheckedTreePath

/-! A legal token pays for its full scan from the decrease of the
remaining input length. The slots port is decremented for an atom,
unchanged for a unary symbol and incremented for a binary symbol. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack
variable {k p : Nat}

def entry (k p n s : Nat) (w : Word) := pos .start w n s k (indexWidth p) 0

theorem Token.step {w r : Word} {d : Nat} (h : Token k p w d r) (n s : Nat) :
    ∃ t, t + 2*r.length ≤ 2*w.length ∧
      scanner.runFrom (entry k p (n+1) (s+1) w) t = entry k p n (s+d) r := by
  suffices scanner.Path (entry k p (n+1) (s+1) w) (2*w.length-2*r.length)
      (entry k p n (s+d) r) by
    obtain ⟨t,l,e⟩ := this
    have := h.short
    exact ⟨_,by omega,e⟩
  let z := indexWidth p
  cases h with
  | atom i r =>
    have l : (putIndex i []).length = z := by simp [z,putIndex_length]
    have a := tag false false false (putIndex i [] ++ r) n s k z 0 (.eat false) rfl rfl
    have b := skip false (putIndex i []) r n (s+0) z k l
    have e : putIndex i r = putIndex i [] ++ r := by rw [← putIndex_append,List.nil_append]
    rw [e]
    exact (a.trans b).mono (by simp only [List.length_cons,List.length_append]; omega)
  | neg r =>
    exact (tag false false true r n s k z 1 .start rfl rfl).mono (by simp; omega)
  | disj r =>
    exact (tag false true false r n s k z 2 .start rfl rfl).mono (by simp; omega)
  | next c r =>
    have a := tag false true true (c.toList ++ r) n s k z 1 (.eat true) rfl rfl
    exact (a.trans (skip true c.toList r n (s+1) k z Vector.length_toList)).mono (by simp; omega)
  | always c r =>
    have a := tag true false false (c.toList ++ r) n s k z 1 (.eat true) rfl rfl
    exact (a.trans (skip true c.toList r n (s+1) k z Vector.length_toList)).mono (by simp; omega)
  | «until» c r =>
    have a := tag true false true (c.toList ++ r) n s k z 2 (.eat true) rfl rfl
    exact (a.trans (skip true c.toList r n (s+2) k z Vector.length_toList)).mono (by simp; omega)

end ATL.Complexity.ATSPromise.Syntax
