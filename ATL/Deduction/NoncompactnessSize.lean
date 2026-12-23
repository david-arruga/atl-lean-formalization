import ATL.Deduction.Noncompactness
import ATL.Model.FiniteUntil

/-! Exact size of a finite witness for the initial segment of the example.
The strict deadline counts the target layer as the first increase. -/
namespace ATL.Noncompactness

def segment (d : Nat) (f : Sentence) := f = goal ∨ ∃ n < d, f = delay n

theorem segment_finite (d : Nat) :
    ∃ fs : List Sentence, ∀ f, segment d f ↔ f ∈ fs := by
  refine ⟨goal :: (List.range d).map delay,fun f => ?_⟩
  simp only [segment,List.mem_cons,List.mem_map,List.mem_range]
  exact or_congr_right (exists_congr fun _ => and_congr_right fun _ => eq_comm)

variable {q : Nat} (G : FiniteCGS 1 q 1)

/-- Start from the empty region. Each application adds the target and
the states from which every next step enters the previous region. -/
def before : Nat → Fin q → Prop
  | 0 => fun _ => False
  | n+1 => G.toModel.untilStep empty (G.toModel.Satisfies (.truth 0))
      (G.toModel.Satisfies (.atom 0)) (before n)

theorem before_goal (s : Fin q) (sat : G.toModel.Satisfies goal s) : before G q s := by
  have inc (n : Nat) : ∀ t, before G n t → before G (n+1) t := by
    induction n with
    | zero => exact fun _ h => False.elim h
    | succ n ih =>
      intro t h
      rcases h with hit | ⟨guard,step⟩
      · exact Or.inl hit
      · exact Or.inr ⟨guard,G.toModel.cpre_mono empty ih step⟩
  have stable := finiteLayer_stable (before G) inc (fun n e =>
    congrArg (G.toModel.untilStep empty (G.toModel.Satisfies (.truth 0))
      (G.toModel.Satisfies (.atom 0))) e)
  apply (G.satisfies_until_least empty (.truth 0) (.atom 0)).2 (before G q) _ s sat
  intro t step
  rw [stable]
  exact step

theorem early_hit (n : Nat) (s : Fin q) (h : before G n s) :
    ∃ i < n, ¬ G.toModel.Satisfies (delay i) s := by
  induction n generalizing s with
  | zero => exact False.elim h
  | succ n ih =>
    rcases h with hit | ⟨_,step⟩
    · exact ⟨0,Nat.succ_pos _,fun miss => miss hit⟩
    · let j : (a : Fin 1) → Fin (G.moveCount s a) := fun a => ⟨0,G.moves_pos s a⟩
      obtain ⟨i,lt,fail⟩ := ih _ ((G.toModel.cpre_empty_iff _ _).mp step j)
      refine ⟨i+1,Nat.succ_lt_succ lt,fun sat => fail ?_⟩
      exact (G.toModel.cpre_empty_iff _ _).mp
        ((G.toModel.satisfies_next_iff_cpre empty _ _).mp sat) j

theorem segment_lower (d : Nat) (s : Fin q) (h : Holds G.toModel s (segment d)) : d < q := by
  obtain ⟨i,lt,miss⟩ := early_hit G q s (before_goal G s (h goal (Or.inl rfl)))
  exact Nat.lt_of_not_ge fun le =>
    miss (h _ (Or.inr ⟨i,Nat.lt_of_lt_of_le lt le,rfl⟩))

theorem sharp (d : Nat) :
    Holds (chain d).toModel (Fin.last d) (segment d) ∧
    ∀ q, ∀ M : FiniteCGS 1 q 1, ∀ s, Holds M.toModel s (segment d) → d+1 ≤ q := by
  refine ⟨?_,fun _ M s h => segment_lower M d s h⟩
  rintro f (rfl | ⟨i,lt,rfl⟩)
  · exact eventual _ _
  · exact (delay_iff ..).mpr lt

end ATL.Noncompactness
