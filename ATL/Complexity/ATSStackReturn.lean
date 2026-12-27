import ATL.Complexity.ATSStackSweep

/-! Flushing the last column and finding the new origin. Each populated
cell, including the column just beyond the old stacks, carries a work
symbol. Thus the first blank seen on the return trip is the marker. -/
namespace ATL.Complexity.ATSStack.Program
open Listing
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A] (P : Program Q K A)

structure Back (w : List Bool) (t : Nat) (x : Int) (s : State Q K A) (l i : Nat) : Prop where
  control : (P.compile.run w t).control = code (PC.back (K := K) (A := A) s.control)
  head : (P.compile.run w t).head = x+i
  marker : (P.compile.run w t).tape x = .blank
  done : ∀ j : Nat, j < l → (P.compile.run w t).tape (x+j+1) = put (col s.stacks j)
  endblank : ∀ j : Nat, l ≤ j → (P.compile.run w t).tape (x+j+1) = .blank

variable {P} {w : List Bool} {t : Nat} {x : Int} {r : State Q K A}
  {l i : Nat} {s : Stacks K A} {q : Q} {es : Edits K A}

theorem Pass.turn (h : P.Pass w t x s q es (i+1) i) (fit : Fits s (i+1)) :
    P.Back w (t+2) x ⟨q,edit es s⟩ (i+2) (i+1) := by
  have b := h.endblank (i+1) (Nat.le_refl _)
  rw [show x + ((i+1 : Nat) : Int) = x+i+1 from by omega] at b
  have last : P.unpack (.blank : Letter K A) = col s (i+1) :=
    (fit.endCol (Nat.le_refl _)).symm
  obtain ⟨c,d,u⟩ := P.compile_step w t (.scan q es (before s i) (col s i))
    (.flush q es (col s i)) (put (col (edit es s) i)) .right h.control rfl (by
      rw [h.head,b,micro,last,shift_col])
  rw [h.head] at d u
  simp only [Motion.offset] at d
  obtain ⟨c',d',v⟩ := P.compile_step w (t+1) (.flush q es (col s i))
    (.back q) (put (col (edit es s) (i+1))) .left c rfl (by
      have e := shift_col es s (i+1)
      rw [fit.endCol (Nat.le_refl _),fit.endCol (Nat.le_succ _)] at e
      rw [micro,← e]; rfl)
  rw [d] at d' v
  refine ⟨c',by rw [d']; simp only [Motion.offset]; omega,?_,?_,?_⟩
  · rw [P.compile_away _ _ _ (by rw [d]; omega),
      P.compile_away _ _ _ (by rw [h.head]; omega),h.marker]
  · intro j hj
    by_cases a : j = i+1
    · subst j
      rw [show x + ((i+1 : Nat) : Int) + 1 = x+i+1+1 from by omega]
      exact v
    rw [P.compile_away _ _ _ (by rw [d]; omega)]
    by_cases e : j = i
    · subst j; exact u
    rw [P.compile_away _ _ _ (by rw [h.head]; omega)]
    exact h.done j (by omega)
  · intro j hj
    rw [P.compile_away _ _ _ (by rw [d]; omega),
      P.compile_away _ _ _ (by rw [h.head]; omega),
      show x+j+1 = x+((j+1 : Nat) : Int) from by omega]
    exact h.endblank _ (by omega)

theorem Back.left (h : P.Back w t x r l (i+1)) (hi : i < l) :
    P.Back w (t+1) x r l i := by
  have d := h.done i hi
  have head : (P.compile.run w t).head = x+i+1 := by rw [h.head]; omega
  obtain ⟨c,k,u⟩ := P.compile_step w t (.back r.control)
    (.back r.control) (put (col r.stacks i)) .left h.control rfl (by
      rw [head,d]; rfl)
  have f : (P.compile.run w (t+1)).tape = (P.compile.run w t).tape := by
    funext j
    by_cases a : j = (P.compile.run w t).head
    · rw [a,u,head,d]
    exact P.compile_away w t j a
  refine ⟨c,by rw [k,head]; simp only [Motion.offset]; omega,?_,?_,?_⟩
  · rw [f,h.marker]
  · rw [f]; exact h.done
  · rw [f]; exact h.endblank

theorem Back.walk (h : P.Back w t x r l i) (hi : i ≤ l) :
    P.Back w (t+i) x r l 0 := by
  induction i generalizing t with
  | zero => exact h
  | succ i ih =>
    rw [show t+i.succ = t+1+i from by omega]
    exact ih (h.left (by omega)) (by omega)

theorem Back.finish (h : P.Back w t x r l 0) (hl : 0 < l) (fit : Fits r.stacks l) :
    P.Ready w (t+1) (x+1) r l := by
  have head : (P.compile.run w t).head = x := by rw [h.head]; omega
  obtain ⟨c,k,_⟩ := P.compile_step w t (.back r.control)
    (.ready r.control) .blank .right h.control rfl (by rw [head,h.marker]; rfl)
  have f (i : Nat) : (P.compile.run w (t+1)).tape (x+1+i) =
      (P.compile.run w t).tape (x+i+1) := by
    rw [P.compile_away _ _ _ (by rw [head]; omega),show x+1+i = x+i+1 from by omega]
  refine ⟨c,by rw [k,head]; rfl,hl,fit,?_,?_,?_⟩
  · intro i hi
    rw [f,h.done i hi,P.unpack_put]
  · intro i _ hi
    rw [f,h.done i hi]
    simp [put]
  · intro i hi
    rw [f,h.endblank _ hi]

end ATL.Complexity.ATSStack.Program
