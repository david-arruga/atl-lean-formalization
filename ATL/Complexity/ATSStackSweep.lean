import ATL.Complexity.ATSStackCompiler

/-! Loop invariant for the rightward sweep. The processed part encodes
the new stacks at a displaced origin, while cells still to be read
retain the old contents. -/
namespace ATL.Complexity.ATSStack.Program
open Listing
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A] (P : Program Q K A)

structure Ready (w : List Bool) (t : Nat) (x : Int) (s : State Q K A) (l : Nat) : Prop where
  control : (P.compile.run w t).control = code (PC.ready (K := K) (A := A) s.control)
  head : (P.compile.run w t).head = x
  pos : 0 < l
  fits : Fits s.stacks l
  valid : ∀ i : Nat, i < l → P.unpack ((P.compile.run w t).tape (x+i)) = col s.stacks i
  nonblank : ∀ i : Nat, 0 < i → i < l → (P.compile.run w t).tape (x+i) ≠ .blank
  endblank : ∀ i : Nat, l ≤ i → (P.compile.run w t).tape (x+i) = .blank

theorem initial_ready (w : List Bool) :
    P.Ready w 0 0 (P.initial w) (max w.length 1) := by
  refine ⟨rfl,rfl,by omega,P.initial_fits w,?_,?_,?_⟩
  · intro i _
    rw [initial_col]
    simp only [Machine.run,Machine.initial,Machine.initialTape,Int.zero_add,
      if_neg (show ¬ (i : Int) < 0 from by omega),Int.toNat_natCast]
    cases w[i]? <;> simp [unpack]
  · intro i hi hl
    have e : i < w.length := by omega
    simp [Machine.run,Machine.initial,Machine.initialTape,List.getElem?_eq_getElem e]
  · intro i hi
    simp [Machine.run,Machine.initial,Machine.initialTape,List.getElem?_eq_none
      (show w.length ≤ i from by omega)]

structure Pass (w : List Bool) (t : Nat) (x : Int) (s : Stacks K A)
    (q : Q) (es : Edits K A) (l i : Nat) : Prop where
  control : (P.compile.run w t).control = code (PC.scan q es (before s i) (col s i))
  head : (P.compile.run w t).head = x + (i : Int) + 1
  marker : (P.compile.run w t).tape x = .blank
  done : ∀ j : Nat, j < i →
    (P.compile.run w t).tape (x+j+1) = put (col (edit es s) j)
  rest : ∀ j : Nat, i < j → j < l →
    P.unpack ((P.compile.run w t).tape (x+j)) = col s j ∧
    (P.compile.run w t).tape (x+j) ≠ .blank
  endblank : ∀ j : Nat, l ≤ j → (P.compile.run w t).tape (x+j) = .blank

variable {P} {w : List Bool} {t : Nat} {x : Int} {r : State Q K A}
  {l i : Nat} {s : Stacks K A} {q : Q} {es : Edits K A}

theorem Ready.enter (h : P.Ready w t x r l) (live : P.answer r.control = none)
    (cmd : P.instruction r.control (tops r.stacks) = (q,es)) :
    P.Pass w (t+1) x r.stacks q es l 0 := by
  have top := h.valid 0 h.pos
  simp only [Int.ofNat_zero,Int.add_zero] at top
  obtain ⟨c,d,u⟩ := P.compile_step w t (.ready r.control)
    (.scan q es none (col r.stacks 0)) .blank .right h.control live (by
      rw [h.head,micro,top,← tops_eq,cmd])
  rw [h.head] at d u
  refine ⟨c,by simpa [Motion.offset] using d,u,by simp,?_,?_⟩
  · intro j hj hjl
    rw [P.compile_away _ _ _ (by rw [h.head]; omega)]
    exact ⟨h.valid j hjl,h.nonblank j hj hjl⟩
  · intro j hj
    rw [P.compile_away _ _ _ (by rw [h.head]; have := h.pos; omega)]
    exact h.endblank j hj

theorem Pass.advance (h : P.Pass w t x s q es l i) (step : i+1 < l) :
    P.Pass w (t+1) x s q es l (i+1) := by
  have ⟨a,b⟩ := h.rest (i+1) (by omega) step
  have eq : x + ((i+1 : Nat) : Int) = x+i+1 := by omega
  rw [eq] at a b
  obtain ⟨c,d,u⟩ := P.compile_step w t (.scan q es (before s i) (col s i))
    (.scan q es (some (col s i)) (col s (i+1))) (put (col (edit es s) i)) .right h.control rfl (by
      rw [h.head,micro,a,shift_col]
      exact b)
  rw [h.head] at d u
  refine ⟨c,by rw [d]; simp only [Motion.offset]; omega,?_,?_,?_,?_⟩
  · rw [P.compile_away _ _ _ (by rw [h.head]; omega),h.marker]
  · intro j hj
    by_cases e : j = i
    · subst j; exact u
    · rw [P.compile_away _ _ _ (by rw [h.head]; omega)]
      exact h.done j (by omega)
  · intro j hj hjl
    rw [P.compile_away _ _ _ (by rw [h.head]; omega)]
    exact h.rest j (by omega) hjl
  · intro j hj
    rw [P.compile_away _ _ _ (by rw [h.head]; omega)]
    exact h.endblank j hj

theorem Ready.sweep (h : P.Ready w t x r l) (live : P.answer r.control = none)
    (cmd : P.instruction r.control (tops r.stacks) = (q,es)) (hi : i < l) :
    P.Pass w (t+1+i) x r.stacks q es l i := by
  induction i with
  | zero => exact h.enter live cmd
  | succ i ih => exact (ih (by omega)).advance hi

end ATL.Complexity.ATSStack.Program
