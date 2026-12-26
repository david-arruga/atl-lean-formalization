import ATL.Satisfiability.TreeBoolean

/-! Correctness of the tabulated Boolean nonemptiness solver. Both
iterations have a fixed explicit bound. No equality on letters is needed. -/
namespace ATL.AlternatingTree.Data.Represents
variable {L Q : Type} {d : Nat} {D : Data L Q d} {M : Machine L Q d}
  [DecidableEq Q] (h : D.Represents M)
include h

theorem domain_iff (p : Pair Q) : denotes D.domain p ↔ M.valid p := by
  constructor
  · rintro ⟨c,m,rfl⟩
    exact (h.valid c).mp (List.mem_filter.mp m).2
  · intro v
    obtain ⟨c,m,rfl⟩ := Cell.complete M.states p v.1 (fun _ z => (v.2 _ z).1)
    exact ⟨c,List.mem_filter.mpr ⟨by rw [h.states]; exact m,(h.valid c).mpr v⟩,rfl⟩

theorem pre_iff (ys : List (Cell Q)) (c : Cell Q) (v : M.valid c.view) :
    D.preB ys c = true ↔ M.pre (denotes ys) c.view := by
  simp only [preB,List.any_eq_true,Bool.and_eq_true,h.legal,List.all_eq_true,
    List.mem_finRange,forall_const,member_iff,h.states,h.alphabet]
  constructor
  · rintro ⟨⟨a,t⟩,_,b,r⟩
    refine ⟨a,family t,b,fun i => ?_⟩
    rw [← h.send c a t i b]
    exact r i
  · rintro ⟨a,R,b,r⟩
    obtain ⟨t,m,rfl⟩ := choices_complete v b
    refine ⟨(a,t),m,b,fun i => ?_⟩
    rw [h.send c a t i b]
    exact r i

theorem phases_iff (xs : List (Cell Q)) (k : Nat) (p : Pair Q) :
    denotes (D.phases xs k) p ↔ M.valid p ∧ M.phase (denotes xs) k p := by
  induction k generalizing p with
  | zero =>
    rw [phases,filter_iff _ _ (M.phase (denotes xs) 0),h.domain_iff]
    intro c m
    rw [Bool.and_eq_true,clear_iff,h.pre_iff _ _ ((h.domain_iff _).mp ⟨c,m,rfl⟩)]
    rfl
  | succ k ih =>
    rw [phases,filter_iff _ _ (M.phase (denotes xs) (k+1)),h.domain_iff]
    intro c m
    have v := (h.domain_iff _).mp ⟨c,m,rfl⟩
    rw [h.pre_iff _ _ v,Machine.phase]
    unfold Machine.pre
    apply exists_congr
    intro a
    apply exists_congr
    intro R
    apply and_congr_right
    intro b
    apply forall_congr'
    intro i
    by_cases z : c.waitSet.isEmpty = true
    · simp [z,(clear_iff c).mp z]
    · rw [if_neg z,filter_iff xs _ (denotes (D.phases xs k)) (fun _ _ => member_iff _ _),ih]
      have nc : ¬ c.view.clear := fun b => z ((clear_iff c).mpr b)
      simp [nc,M.child_valid b i]

theorem rounds_iff (k : Nat) (p : Pair Q) : denotes (D.rounds k) p ↔ M.outer k p := by
  induction k generalizing p with
  | zero => exact h.domain_iff p
  | succ k ih =>
    have eq : denotes (D.rounds k) = M.outer k := funext fun x => propext (ih x)
    rw [rounds,filter_iff _ _ (denotes (D.phases (D.rounds k) (3 ^ D.states.length)))
      (fun _ _ => member_iff _ _),h.phases_iff,eq,h.states]
    change _ ↔ M.outer k p ∧ M.phase _ _ p
    exact and_congr_right fun a => and_iff_right (M.outer_valid k p a)

theorem correct : D.nonemptyB = true ↔ ∃ V, M.Accepts V := by
  rw [nonemptyB,member_iff,h.rounds_iff,h.states,h.start,← M.decision]
  have e : (Cell.mk [M.start] []).view = M.init := by
    apply Cell.extensional <;> simp [Cell.view,Machine.init]
  rw [e]
  rfl

end ATL.AlternatingTree.Data.Represents
