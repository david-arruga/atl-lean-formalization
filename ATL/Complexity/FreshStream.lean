import ATL.Complexity.FreshToken

/-! A stream is a concatenation of tokens. A failed scan excludes every
nonempty stream, including every complete tree. -/
namespace ATL.Complexity.FreshStream
open Encoding Instructions FreshCode OpPositions
variable {k p : Nat}

def Bad (k p : Nat) (w : Word) :=
  ∀ (o : Op k p) (os : List (Op k p)), w ≠ put o (bits os)

theorem broken {w : Word} (h : read k p w = none) : Bad k p w := by
  rintro o os rfl
  rw [read_put] at h
  contradiction

theorem earlier {w : Word} (o : Op k p) (ne : w ≠ []) (bad : Bad k p w) :
    Bad k p (put o w) := by
  intro u us e
  have x := congrArg (read k p) e
  rw [read_put,read_put] at x
  have eq := (Prod.mk.inj (Option.some.inj x)).2
  cases us with
  | nil => exact ne eq
  | cons a t => exact bad a t eq

theorem excludes {w : Word} (h : Bad k p w) (f : InputFormula k p) :
    w ≠ putTree f [] := by
  have e : bits (code f) = putTree f [] := same_bits f []
  rw [← e]
  have step (o : Op k p) (os : List (Op k p)) : w ≠ bits (o :: os) := h o os
  cases f <;> simp only [code] <;> exact step _ _

theorem unique {xs ys : List (Op k p)} (h : bits xs = bits ys) : xs = ys := by
  have bound (os : List (Op k p)) : os.length ≤ (bits os).length / 3 := by
    induction os with
    | nil => simp
    | cons o os ih =>
      change (o :: os).length ≤ (put o (bits os)).length / 3
      rw [OpPositions.append,List.length_append,List.length_cons]
      have := width o
      omega
  have eq (os : List (Op k p)) : load k p (bits os) = some os.reverse := by
    simpa [load,bits] using collect_code os [] _ (bound os)
  have e := eq xs
  rw [h,eq] at e
  exact List.reverse_inj.mp (Option.some.inj e).symm

theorem canonical {os : List (Op k p)} (f : InputFormula k p) (h : bits os = putTree f []) :
    bits (os.map wide) = putTree f.withOutsider [] := by
  have eq : bits (code f) = putTree f [] := same_bits f []
  rw [unique (h.trans eq.symm),tree]
  exact same_bits ..

end ATL.Complexity.FreshStream
