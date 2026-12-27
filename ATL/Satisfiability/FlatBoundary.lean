import ATL.Satisfiability.FlatThree

/-! The positive-signature restriction is necessary. A matrix with no inner variables has no named players, even when its outer block can make it true. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
theorem noPlayers (B : Form n 0) : ¬ (reduce (universal 0 0) B).TightSatisfiable :=
  (empty_support _ (fun i => Fin.elim0 i)).1

theorem exact (r t : Nat) (B : Form n (r+t)) (b : propOnly B) :
    (reduce (universal r t) B).TightSatisfiable ↔ 0 < r+t ∧ three r t B := by
  by_cases e : 0 < r+t
  · rw [← three_iff e B b,and_iff_right e]
  · have a : r = 0 := by omega
    have d : t = 0 := by omega
    subst r t
    exact iff_of_false (noPlayers B) (fun h => e h.1)

theorem package (r t : Nat) (B : Form n (r+t)) (b : propOnly B) :
    let f := reduce (universal r t) B
    nextOnly f ∧ (∀ i, f.support i) ∧ f.nodeCount = B.nodeCount + 10*n + 13*(r+t) + 19 ∧
      (f.TightSatisfiable ↔ 0 < r+t ∧ three r t B) :=
  ⟨flat _ _ b,supportAll _ _,size _ _,exact r t B b⟩

end ATL.Flat
