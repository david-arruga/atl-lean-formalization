import ATL.Complexity.ATSStackOracleLift
import ATL.Complexity.ATSStackReturn

/-! Every strict interior time of a sweep has a scan, flush or return
state. Only the two endpoints can be ready for a dispatch. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {K A I : Type} [Listing K] [Listing A] [Listing I]
  {R : Program I K A} {w : Word} {x : Int} {t i l : Nat}
  {q : I} {s : Stacks K A} {es : Edits K A}

theorem flush (h : R.Pass w t x s q es (i+1) i) (fit : Fits s (i+1)) :
    internal (read (R.compile.run w (t+1)).control : PC I K A) = true := by
  have b := h.endblank (i+1) (Nat.le_refl _)
  rw [show x + ((i+1 : Nat) : Int) = x+i+1 from by omega] at b
  have last : R.unpack (.blank : Letter K A) = col s (i+1) :=
    (fit.endCol (Nat.le_refl _)).symm
  have c := (R.compile_step w t (.scan q es (before s i) (col s i))
    (.flush q es (col s i)) (put (col (edit es s) i)) .right h.control rfl (by
      rw [h.head,b,Program.micro,last,shift_col])).1
  rw [c,read_code]; rfl

theorem returning {r : ATSStack.State I K A} (h : R.Back w t x r l i)
    (hi : i ≤ l) (d : Nat) (hd : d ≤ i) :
    internal (read (R.compile.run w (t+d)).control : PC I K A) = true := by
  induction d generalizing i t with
  | zero => rw [Nat.add_zero,h.control,read_code]; rfl
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show t+d.succ = t+1+d from by omega]
      exact ih (h.left (by omega)) (by omega) (by omega)

theorem interior {r : ATSStack.State I K A} (h : R.Ready w t x r l)
    (live : R.answer r.control = none)
    (d : Nat) (pos : 0 < d) (lt : d < 2*l+3) :
    internal (read (R.compile.run w (t+d)).control : PC I K A) = true := by
  obtain ⟨q,es,cmd⟩ : ∃ q es, R.instruction r.control (tops r.stacks) = (q,es) :=
    ⟨_,_,rfl⟩
  cases l with
  | zero => have := h.pos; omega
  | succ i =>
    by_cases early : d ≤ i+1
    · have a := h.sweep live cmd (show d-1 < i+1 from by omega)
      rw [show t+d = t+1+(d-1) by omega,a.control,read_code]
      rfl
    have a := h.sweep live cmd (Nat.lt_succ_self i)
    by_cases eq : d = i+2
    · rw [show t+d = t+1+i+1 by omega]
      exact flush a h.fits
    rw [show t+d = (t+1+i+2)+(d-(i+3)) by omega]
    exact returning (a.turn h.fits) (by omega) _ (by omega)

end ATL.Complexity.ATSStack.Oracle
