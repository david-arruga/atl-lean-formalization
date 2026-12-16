import ATL.Complexity.PrefixTrace

/-! Compute the proposal width in a single pass from the last
active digit. At height zero even the first read is skipped. -/
namespace ATL.Complexity.PrefixWidth
open ActiveMenus PrefixMachine WordPath ProposalStream
variable {q B : Nat} (d : Config q)

structure Reg where
  n : Nat
  w : Nat

def scan : Machine Reg where
  tick z :=
    let x := d.dir (z.n+1)
    ⟨z.n+1,(if d.mask x.player then x.radix else 1)*z.w⟩
  legal B z :=
    let x := d.dir (z.n+1)
    z.n < d.height ∧ d.height ≤ B ∧ x.player < d.players ∧ d.players ≤ B ∧
    x.radix*z.w ≤ B ∧ x.radix ≤ B ∧ z.w ≤ B
  halt z := z.n == d.height

theorem path (bd : Bound d B) (xs : List Entry) (fit : Fits d xs)
    (depth : xs.length ≤ d.height) (vol : volume xs ≤ B) :
    Path (scan d) B ⟨0,1⟩ xs.length ⟨xs.length,width d.mask xs⟩ := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [Fits] at fit
    rw [List.length_cons] at depth
    change x.radix * volume xs ≤ B at vol
    have r := Nat.le_trans (Nat.le_mul_of_pos_right x.radix (positive xs)) vol
    have v := Nat.le_trans (Nat.le_mul_of_pos_left (volume xs)
      (show 0 < x.radix by have := x.active; omega)) vol
    have w := (widthBound d.mask xs).2
    rw [List.length_cons]
    refine join (ih fit.2.2 (by omega) v) (.step ?_ ?_ ?_)
    · simp [scan,show xs.length ≠ d.height by omega]
    · simp only [scan,fit.1]
      exact ⟨depth,bd.depth,fit.2.1,bd.players,Nat.le_trans (Nat.mul_le_mul_left _ w) vol,
        r,Nat.le_trans w v⟩
    · simp only [scan,fit.1,width]
      exact .refl _

def run := (execute (scan d) d.height ⟨0,1⟩).w

theorem correct (bd : Bound d B) (xs : List Entry) (fit : Fits d xs)
    (depth : xs.length = d.height) (vol : volume xs ≤ B) : run d = width d.mask xs := by
  have p := path d bd xs fit (Nat.le_of_eq depth) vol
  rw [run,stops p (by simp [scan,depth]) (Nat.le_of_eq depth)]

end ATL.Complexity.PrefixWidth
