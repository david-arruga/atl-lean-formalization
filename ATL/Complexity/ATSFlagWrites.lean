import ATL.Complexity.ATSFlagMachine

/-! A scan consumes its specified prefix and prepends the reversed
emission. Arbitrary unread source and arbitrary past output are
preserved. The cost of the general packed traversal is quadratic in
the length of the packed input, independently of nesting depth. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSStack
open ATSPrintVisit (Track stacks)

def Writes (a b : Control) (u v : Word) (t : Nat) :=
  ∀ s r : Word, program.Path ⟨a,stacks (u ++ s) r⟩ t ⟨b,stacks s (v.reverse ++ r)⟩

variable {a b c : Control} {u v w z : Word} {t i : Nat}

theorem Writes.seq (h : Writes a b u v t) (k : Writes b c w z i) :
    Writes a c (u ++ w) (v ++ z) (t+i) := by
  intro s r
  rw [List.append_assoc,List.reverse_append,List.append_assoc]
  exact (h _ _).trans (k _ _)

theorem Writes.mono (h : Writes a b u v t) (le : t ≤ i) : Writes a b u v i := by
  intro s r
  exact (h s r).mono le

def liftVisit (x : State ATSPrintVisit.Control Track Bool) : S :=
  ⟨.visit x.control,x.stacks⟩

theorem liftPath {x y : State ATSPrintVisit.Control Track Bool}
    (h : ATSPrintVisit.program.Path x t y) :
    program.Path (liftVisit x) t (liftVisit y) := by
  obtain ⟨j,l,rfl⟩ := h
  apply Program.Path.mono _ l
  clear l
  induction j with
  | zero => exact Program.Path.refl _
  | succ j ih =>
    rw [Program.runFrom]
    generalize ATSPrintVisit.program.runFrom x j = z at *
    cases e : ATSPrintVisit.program.answer z.control with
    | some res =>
      rw [Program.tick,e]
      exact ih.mono (by omega)
    | none =>
      apply ih.trans
      apply Program.Path.step
      rw [Program.tick,Program.tick,e]
      simp only [program,liftVisit,instruction,e]

theorem square_add (m n : Nat) :
    100*m^2+100*n^2 ≤ 100*(m+n)^2 := by
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

theorem join_bound (h : Writes a b u v (100*u.length^2))
    (k : Writes b c w z (100*w.length^2)) :
    Writes a c (u ++ w) (v ++ z) (100*(u ++ w).length^2) := by
  apply (h.seq k).mono
  rw [List.length_append]
  exact square_add _ _

theorem traverse {α : Type} (f g : α → Word) (xs : List α)
    (start : Writes a b [true] [] 1)
    (body : ∀ x, Writes b a (f x) (g x) (100*(f x).length^2))
    (stop : Writes a c [false] z i) (le : i ≤ 100) :
    Writes a c (pack f xs) (xs.flatMap g ++ z) (100*(pack f xs).length^2) := by
  induction xs with
  | nil => exact stop.mono le
  | cons x xs ih =>
    have e := join_bound (start.mono (show 1 ≤ 100*[true].length^2 by decide))
      (join_bound (body x) ih)
    rw [pack_cons,List.flatMap_cons,List.append_assoc]
    exact e

end ATL.Complexity.ATSFlagScan
