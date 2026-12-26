import ATL.Satisfiability.TreePolynomial

/-! Bounds on the tables used inside the probe clock. In particular
the relation lists and the cells sent down one direction cannot
grow with the number of phase or outer iterations. -/
namespace ATL.AlternatingTree
variable {L Q : Type} {d : Nat}

theorem selection_size {X : Type} {xs ys : List X} (m : ys ∈ subsets xs) :
    ys.length ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [subsets] at m; simp [m]
  | cons x l ih =>
    simp only [subsets,List.mem_append,List.mem_map] at m
    rcases m with h|⟨t,h,rfl⟩
    · exact Nat.le.step (ih h)
    · exact Nat.succ_le_succ (ih h)

theorem relation_size {qs : List Q} {ls : List L} {a : L} {t : Table Q d}
    (m : (a,t) ∈ choices qs ls d) : t.length ≤ qs.length * (d * qs.length) := by
  have b := selection_size (cross_mem.mp m).2
  rw [triples,cross_size,cross_size,List.length_finRange] at b
  exact b

namespace Data
variable (D : Data L Q d) [DecidableEq Q]

def bounded (xs : List (Cell Q)) :=
  xs.length ≤ 3 ^ D.states.length ∧
  ∀ c ∈ xs, c.onSet.length ≤ D.states.length ∧ c.waitSet.length ≤ D.states.length ∧
    ∀ q ∈ c.onSet, q ∈ D.states

theorem domain_bound : D.bounded D.domain := by
  constructor
  · rw [← Cell.count]
    exact List.length_filter_le ..
  intro c m
  obtain ⟨u,b⟩ := List.mem_filter.mp m
  have w := Cell.size D.states c u
  exact ⟨w.1,w.2,fun q h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp b).1 q h)⟩

omit [DecidableEq Q] in
theorem filtered {xs : List (Cell Q)} (b : D.bounded xs) (f : Cell Q → Bool) :
    D.bounded (xs.filter f) :=
  ⟨Nat.le_trans (List.length_filter_le ..) b.1,fun c h => b.2 c (List.mem_filter.mp h).1⟩

theorem phases_bound (xs : List (Cell Q)) (k : Nat) : D.bounded (D.phases xs k) := by
  cases k <;> rw [phases] <;> exact D.filtered D.domain_bound _

theorem rounds_bound (k : Nat) : D.bounded (D.rounds k) := by
  induction k with
  | zero => exact D.domain_bound
  | succ k ih => exact D.filtered ih _

theorem both_bound (i j : Nat) :
    D.bounded ((D.rounds i).filter (member (D.phases (D.rounds i) j))) :=
  D.filtered (D.rounds_bound i) _

theorem send_size (c : Cell Q) (t : Table Q d) (i : Fin d) :
    (D.sendB c t i).onSet.length ≤ D.states.length ∧
    (D.sendB c t i).waitSet.length ≤ D.states.length :=
  ⟨List.length_filter_le ..,List.length_filter_le ..⟩

end Data
end ATL.AlternatingTree
