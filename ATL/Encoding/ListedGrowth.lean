import ATL.Encoding.ListedEndpoint

/-! Output growth of the profile-preserving compiler. These games have
a smaller equivalent model, so the example does not give a lower bound
for arbitrary translations. -/
namespace ATL.Encoding.Listed.Wire.Growth
variable (n : Nat)

def grid : Row (n+1) 1 2 where
  labels := #v[true]
  moves a := if a = 0 then [[0]] else [[0],[0,1]]
  positive _ := by split <;> decide

def source : Source where
  players := ⟨n+1, Nat.succ_pos _⟩
  states := ⟨2, by decide⟩
  atoms := ⟨1, by decide⟩
  start := 1
  rows _ := grid n
  formula := .atom 0

private theorem forced (j : (grid n).Profile) (t : Fin 2) :
    (grid n).common j t ↔ t = 0 := by
  constructor
  · intro h
    have mem := h 0
    have only : ∀ i : Fin 1, t ∈ ([ [0] ] : List (List (Fin 2))).get i → t = 0 := by
      intro i
      have eq : i = 0 := Subsingleton.elim _ _
      rw [eq]
      exact List.mem_singleton.mp
    exact only (j 0) mem
  · rintro rfl a
    have each (xs : List (List (Fin 2))) (all : ∀ x ∈ xs, (0 : Fin 2) ∈ x)
        (i : Fin xs.length) : (0 : Fin 2) ∈ xs.get i := all _ (List.get_mem ..)
    apply each ((grid n).moves a) _ (j a)
    simp only [grid]
    split <;> simp

theorem valid : (source n).Valid := fun _ j => ⟨(0 : Fin 2), forced n j⟩

private theorem choice_count : choices (grid n).menus = 1 + 2*n := by
  rw [choices, List.finRange_succ]
  simp [List.map_map, Row.menus, grid, Fin.succ_ne_zero, Function.comp_def, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm]

private theorem weight_count : (grid n).weight = 1 + 3*n := by
  rw [Row.weight, List.finRange_succ]
  simp [List.map_map, grid, Fin.succ_ne_zero, Function.comp_def, mass, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm, Nat.add_comm]

private theorem uniform (k : Nat) :
    entries (fun _ : Fin k => (⟨2,by decide⟩ : Block.Positive)) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [entries,Nat.pow_succ]; exact congrArg (· * 2) ih

theorem per_state : entries (grid n).menus = 2^n := by
  have eq : tailMenus (grid n).menus = fun _ => ⟨2,by decide⟩ := by
    funext a
    apply Subtype.ext
    simp [tailMenus, Row.menus, grid, Fin.succ_ne_zero]
  rw [entries, eq, uniform]
  exact Nat.mul_one _

theorem transitions : (source n).target.game.transitionCount = 2^(n+1) := by
  rw [GameBounds.count_eq]
  change ((List.finRange 2).map fun _ => entries (grid n).menus).sum = _
  rw [per_state, List.map_const', List.length_finRange, List.sum_replicate_nat,
    Nat.pow_succ, Nat.mul_comm]

private theorem menus : (source n).menuEntries = 2 * (1 + 2*n) := by
  change ((List.finRange 2).map fun _ => choices (grid n).menus).sum = _
  rw [choice_count, List.map_const', List.length_finRange, List.sum_replicate_nat]

private theorem memberships : (source n).memberships = 2 * (1 + 3*n) := by
  change ((List.finRange 2).map fun _ => (grid n).weight).sum = _
  rw [weight_count, List.map_const', List.length_finRange, List.sum_replicate_nat]

private theorem framing : (source n).framing = n + 12 := by
  change n+1+1+(1+1)+(2+1)+1+4 = _
  omega

theorem source_length : (encode (source n)).length = 23*n + 24 := by
  rw [length, framing, menus, memberships]
  change n+12 + 2*(1+(n+1)) + 2*(2*(1+2*n)) + 2*(1+3*n)*(1+1) = _
  omega

theorem target_size : (encodeGame (source n).target).length = 7*n + 18 + 2^(n+1) := by
  rw [target_length _ (valid n), framing, menus, transitions]
  change n+12 + 2*(1+(n+1)) + 2*(1+2*n) + 2^(n+1)*1 = _
  omega

theorem expansion :
    ∃ w v, w.length = 23*n+24 ∧ (execute w).1 = .emitted v ∧
      v.length = 7*n+18+2^(n+1) := by
  exact ⟨encode (source n), encodeGame (source n).target, source_length n,
    by rw [erasure, emitted_iff]; exact ⟨_,rfl,valid n,rfl⟩, target_size n⟩

/-- Collapsing the constant-label game preserves every ATL statement.
The single row has one action per player and a single destination. -/
def small : GameInput where
  players := ⟨n+1, Nat.succ_pos _⟩
  states := ⟨1, by decide⟩
  atoms := ⟨1, by decide⟩
  start := 0
  rows _ := { labels := #v[true], menus := fun _ => ⟨1,by decide⟩, next := fun _ => 0 }
  formula := .atom 0

private theorem ones (k : Nat) :
    entries (fun _ : Fin k => (⟨1,by decide⟩ : Block.Positive)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [entries]; exact (congrArg (· * 1) ih).trans rfl

theorem small_length : (encodeGame (small n)).length = 3*n+15 := by
  rw [encodeGame_length]
  change n+1+1+(1+1)+(1+1)+1 +
    ((List.finRange 1).map fun _ =>
      1 + ((List.finRange (n+1)).map fun _ => 1+1).sum +
        entries (fun _ : Fin (n+1) => ⟨1, by decide⟩) * 1).sum + 4 = _
  simp only [ones, List.map_const', List.length_finRange, List.sum_replicate_nat]
  omega

theorem collapse :
    ((source n).system (valid n)).toModel.AlternatingBisimulation
      (small n).game.toModel (fun _ _ => True) := by
  let M := ((source n).system (valid n)).toModel
  let N := (small n).game.toModel
  constructor
  · intro s t _ p
    change Fin 1 at p
    have e : p = 0 := Subsingleton.elim _ _
    subst p
    rfl
  · intro s t _ C m
    refine ⟨fun a _ => Classical.choice (N.actionNonempty t a), fun _ _ => ?_⟩
    obtain ⟨u, h⟩ := M.moveOutcome_nonempty C s m
    exact ⟨u,h,trivial⟩
  · intro t s _ C m
    refine ⟨fun a _ => Classical.choice (M.actionNonempty s a), fun _ _ => ?_⟩
    obtain ⟨u, h⟩ := N.moveOutcome_nonempty C t m
    exact ⟨u,h,trivial⟩

theorem same_truth (f : Formula (Fin (n+1)) (Fin 1)) (s : Fin 2) :
    ((source n).system (valid n)).toModel.Satisfies f s ↔
      (small n).game.toModel.Satisfies f (0 : Fin 1) :=
  (collapse n).satisfies_iff f trivial

end ATL.Encoding.Listed.Wire.Growth
