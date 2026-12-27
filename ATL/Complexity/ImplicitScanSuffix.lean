import ATL.Complexity.ImplicitScanStep

/-! The last outstanding operand stops the scan before the suffix. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise.Syntax (K Q pos)
variable {k : Nat}

theorem Token.path {w r : Word} {d : Nat} (h : Token k w d r) (n s : Nat) :
    scanner.Path (entry k (n+1) (s+1) w) (2*w.length-2*r.length) (entry k n (s+d) r) := by
  obtain ⟨t,l,e⟩ := h.step n s
  exact ⟨t,by omega,e⟩

theorem guardPath (f : Guard k) (r : Word) (n s : Nat) :
    scanner.Path (entry k (n+f.size) (s+1) (Wire.put f r))
      (2*(Wire.put f r).length-2*r.length) (entry k n s r) := by
  induction f generalizing n s r with
  | top => exact (Token.top (k:=k) r).path n s
  | atom i v => exact (Token.atom i v r).path n s
  | neg f ih =>
    rw [Guard.size,show n + (f.size + 1) = n + f.size + 1 by omega,Wire.put]
    exact (((Token.neg (k:=k) (Wire.put f r)).path (n+f.size) s).trans
      (ih r n s)).mono (by simp only [List.length_cons,Wire.length]; omega)
  | conj f g ih jh =>
    rw [Guard.size,show n + (f.size + g.size + 1) = n + g.size + f.size + 1 by omega,Wire.put]
    exact ((((Token.conj (k:=k) (Wire.put f (Wire.put g r))).path (n+g.size+f.size) s).trans
      (ih _ (n+g.size) (s+1))).trans (jh r n s)).mono
        (by simp only [List.length_cons,Wire.length]; omega)
  | disj f g ih jh =>
    rw [Guard.size,show n + (f.size + g.size + 1) = n + g.size + f.size + 1 by omega,Wire.put]
    exact ((((Token.disj (k:=k) (Wire.put f (Wire.put g r))).path (n+g.size+f.size) s).trans
      (ih _ (n+g.size) (s+1))).trans (jh r n s)).mono
        (by simp only [List.length_cons,Wire.length]; omega)

def after (k : Nat) (w : Word) :=
  (scanner.runFrom (entry k w.length 1 w) (2*w.length+1)).stacks .src

theorem suffix_put (g : Guard k) (r : Word) : after k (Wire.put g r) = r := by
  let n := (Wire.put g r).length - g.size
  have e : n + g.size = (Wire.put g r).length := by unfold n; rw [Wire.length]; omega
  have a := guardPath g r n 0
  rw [e] at a
  have b : scanner.Path (entry k n 0 r) 1 (pos .done r n 0 0 (indexWidth k) 0) := by
    cases n <;> exact .step rfl
  unfold after
  rw [scanner.stable (a.trans b) (b:=true) rfl (by omega)]
  rfl

theorem suffix_bits (g : Guard k) (r : Word) :
    after k ((Wire.field k).bits g ++ r) = r := by
  change after k (Wire.put g [] ++ r) = r
  rw [← Wire.append,List.nil_append,suffix_put]

end ATL.Complexity.Implicit.Reader
