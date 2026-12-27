import ATL.Satisfiability.BlockDecode

/-! The finite forward expansion has one block per source state.
At interior transitions every legal profile has the same successor.
Only the final profile of the block selects the next source state. -/
namespace ATL.Block
variable {A S : Type} {p : Nat} (M : Model A S (Fin p))
abbrev Phase (p : Nat) := Fin (width p)
def zero (p : Nat) : Phase p := ⟨0,by unfold width; omega⟩

def paint (s : S) (i : Nat) :=
  i = 0 ∨ i = 1 ∨ ∃ a : Fin p, i = slot a ∧ M.label s a

def expand : Model A (S × Phase p) (Fin 1) where
  Action x := M.Action x.1
  actionNonempty x := M.actionNonempty x.1
  next x j := if h : x.2.val+1 < width p then (x.1,⟨x.2.val+1,h⟩)
    else (M.next x.1 j,zero p)
  label x _ := paint M x.1 x.2.val

theorem interior (s : S) (i : Phase p) (h : i.val+1 < width p)
    (C : A → Prop) (Y : S × Phase p → Prop) :
    (expand M).cpre C Y (s,i) ↔ Y (s,⟨i.val+1,h⟩) := by
  have eq (j) : (expand M).next (s,i) j = (s,⟨i.val+1,h⟩) := by simp [expand,h]
  constructor
  · rintro ⟨m,g⟩
    obtain ⟨j,hj⟩ := (expand M).exists_completion C (s,i) m
    exact (eq j) ▸ g j hj
  · intro y
    exact ⟨fun a _ => Classical.choice (M.actionNonempty s a),fun j _ => (eq j).symm ▸ y⟩

theorem last (s : S) (i : Phase p) (h : i.val+1 = width p)
    (C : A → Prop) (Y : S × Phase p → Prop) :
    (expand M).cpre C Y (s,i) ↔ M.cpre C (fun t => Y (t,zero p)) s := by
  have eq (j) : (expand M).next (s,i) j = (M.next s j,zero p) := by simp [expand,h]
  constructor
  · rintro ⟨m,g⟩
    exact ⟨m,fun j hj => Eq.mp (congrArg Y (eq j)) (g j hj)⟩
  · rintro ⟨m,g⟩
    exact ⟨m,fun j hj => (eq j).symm ▸ g j hj⟩

theorem marked (s : S) (i : Phase p) : (expand M).Satisfies mark (s,i) ↔ i.val = 0 := by
  rw [mark,Model.satisfies_conj,Model.satisfies_next_iff_cpre]
  by_cases h : i.val+1 < width p
  · rw [interior M s i h]
    change paint M s i.val ∧ paint M s (i.val+1) ↔ _
    constructor
    · rintro ⟨a,b⟩
      rcases a with a|a|⟨x,e,_⟩ <;> rcases b with b|b|⟨y,f,_⟩ <;>
        (try simp only [slot] at *) <;> omega
    · intro a; exact ⟨.inl a,.inr (.inl (by omega))⟩
  · have l := i.isLt
    unfold width at h l
    refine iff_of_false (fun g => ?_) (by omega)
    have a : paint M s i.val := g.1
    rcases a with a|a|⟨x,e,_⟩ <;> (try simp only [slot] at *) <;> omega

theorem arranged (s : S) (i : Phase p) (d : Nat) (pos : 0 < i.val)
    (e : i.val+d+1 = width p) : (expand M).Satisfies (schedule (d+1)) (s,i) := by
  induction d generalizing i with
  | zero =>
    rw [schedule,Model.satisfies_conj,Model.satisfies_next_iff_cpre,last M s i e]
    refine ⟨fun h => (by omega : i.val ≠ 0) ((marked M s i).mp h),?_⟩
    exact ⟨fun a _ => Classical.choice (M.actionNonempty s a),
      fun j _ => (marked M _ _).mpr rfl⟩
  | succ d ih =>
    rw [schedule,Model.satisfies_conj,Model.satisfies_next_iff_cpre,
      interior M s i (by omega)]
    exact ⟨fun h => (by omega : i.val ≠ 0) ((marked M s i).mp h),
      ih _ (by simp) (by simp; omega)⟩

theorem framed (s : S) : (expand M).Satisfies (frame (2*p+2)) (s,zero p) := by
  refine ((expand M).satisfies_conj ..).mpr ⟨(marked M _ _).mpr rfl,?_⟩
  apply (expand M).safe_of_invariant empty ((expand M).Satisfies (law (2*p+2)))
    (fun _ => True) _ _ trivial
  rintro ⟨t,i⟩ _
  refine ⟨((expand M).satisfies_imp ..).mpr (fun m => ?_), (expand M).cpre_true _ _⟩
  have e := (marked M _ _).mp m
  rw [Model.satisfies_next_iff_cpre,interior M t i (by unfold width; omega)]
  exact arranged M _ _ (2*p+1) (by simp) (by simp [width,e]; omega)

end ATL.Block
