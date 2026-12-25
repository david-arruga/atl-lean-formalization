import ATL.Satisfiability.HintikkaBoard

/-! Finite derivations of GS09 4.7 and 4.8 give numeric priorities.
Only the set of profiles at the current vertex needs to be finite. -/
namespace ATL.Hintikka.Tableau.Board
open Form
variable {n : Nat} {P S : Type} (B : Board n P S)

def profiles (s : S) : List (B.V s) :=
  (List.finRange ((B.order s).width ^ n)).map (MoveTable.profileOfIndex (B.positive s))

theorem complete (s : S) (v : B.V s) : v ∈ B.profiles s :=
  List.mem_map.mpr ⟨_,List.mem_finRange (MoveTable.childIndex v),
    MoveTable.profile_index (B.positive s) v⟩

/-- At nonterminal occurrences the continuation test is supplied by
downward saturation. A negative grand request uses every profile. -/
inductive Realized (f : F n P) : S → Prop where
  | hit {s} : B.label s f → ¬ pending (B.label s) f → Realized f s
  | step {s} : B.label s f → pending (B.label s) f →
      (child : ∀ v, B.follows s v f → S) →
      (∀ v h, B.edge s v (child v h)) → (∀ v h, Realized f (child v h)) → Realized f s

def layer (f : F n P) : Nat → S → Prop
  | 0, s => ¬ pending (B.label s) f
  | k+1, s => ¬ pending (B.label s) f ∨
      ∀ v, B.follows s v f → ∃ t, B.edge s v t ∧ layer f k t

variable {B} {f : F n P} {s : S}

theorem later {k : Nat} (h : B.layer f k s) : B.layer f (k+1) s := by
  induction k generalizing s with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [layer] at h ⊢
    refine h.imp_right fun g v w => ?_
    obtain ⟨t,e,b⟩ := g v w
    exact ⟨t,e,ih b⟩

theorem grow {k j : Nat} (le : k ≤ j) (h : B.layer f k s) : B.layer f j s := by
  induction le with
  | refl => exact h
  | step _ ih => exact later ih

theorem uniform {X : Type} {R : X → Prop} (l : List X) (child : ∀ x, R x → S)
    (ih : ∀ x h, ∃ k, B.layer f k (child x h)) :
    ∃ k, ∀ x ∈ l, ∀ h, B.layer f k (child x h) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ind =>
    obtain ⟨k,b⟩ := ind
    by_cases h : R x
    · obtain ⟨j,a⟩ := ih x h
      refine ⟨max j k,?_⟩
      intro y m u
      rcases List.mem_cons.mp m with rfl|e
      · exact grow (Nat.le_max_left ..) a
      · exact grow (Nat.le_max_right ..) (b y e u)
    · exact ⟨k,fun y m u => b y ((List.mem_cons.mp m).resolve_left
        (fun e => h (e ▸ u))) u⟩

theorem finite_rank (a : B.Realized f s) : ∃ k, B.layer f k s := by
  induction a with
  | hit _ h => exact ⟨0,h⟩
  | @step r _ _ child e _ ih =>
    obtain ⟨k,b⟩ := uniform (B.profiles r) child ih
    exact ⟨k+1,.inr fun v h => ⟨_,e v h,b v (B.complete r v) h⟩⟩

theorem minimum {R : Nat → Prop} (h : ∃ i, R i) :
    ∃ k, R k ∧ ∀ j, R j → k ≤ j := by
  obtain ⟨i,a⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : ∃ j, j < i ∧ R j
    · obtain ⟨j,c,d⟩ := b
      exact ih j c d
    · exact ⟨i,a,fun j e => Nat.le_of_not_gt fun c => b ⟨j,c,e⟩⟩

def Finished (B : Board n P S) :=
  ∀ s f, pending (B.label s) f → B.Realized f s

structure Ranks (B : Board n P S) where
  rank : S → F n P → Nat
  lower : ∀ s f v, pending (B.label s) f → B.follows s v f →
    ∃ t, B.edge s v t ∧ rank t f < rank s f

theorem ranked (done : B.Finished) : Nonempty B.Ranks := by
  have ex (s : S) (f : F n P) : ∃ k, B.layer f k s := by
    by_cases h : pending (B.label s) f
    · exact finite_rank (done s f h)
    · exact ⟨0,h⟩
  let r (s : S) (f : F n P) := (minimum (ex s f)).choose
  refine ⟨⟨r,?_⟩⟩
  intro s f v a b
  have z : B.layer f (r s f) s := (minimum (ex s f)).choose_spec.1
  cases h : r s f with
  | zero =>
    rw [h,layer] at z
    exact (z a).elim
  | succ k =>
    rw [h,layer] at z
    obtain ⟨t,e,g⟩ := z.resolve_left (by exact fun d => d a) v b
    exact ⟨t,e,Nat.lt_succ_of_le ((minimum (ex t f)).choose_spec.2 k g)⟩

end ATL.Hintikka.Tableau.Board
