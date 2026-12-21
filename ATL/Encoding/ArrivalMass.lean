import ATL.Encoding.ArrivalCorrect

/-! Exact cardinalities of the actual reduced lists, including every start. -/
namespace ATL.Encoding.Listed.Forward
variable (x : GameInput)

private theorem bump {n : Nat} (l : List (Fin n)) (f g : Fin n → Nat) (i : Fin n)
    (hi : f i = g i + 1) (rest : ∀ j, i ≠ j → f j = g j) (nd : l.Nodup) (mem : i ∈ l) :
    (l.map f).sum = (l.map g).sum + 1 := by
  induction l with
  | nil => cases mem
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases e : i = a
    · subst a
      rw [hi,List.map_congr_left (l := l) (f := f) (g := g)
        (fun j hj => rest j (fun h => ha (h ▸ hj)))]
      omega
    · rw [rest a e, ih hl ((List.mem_cons.mp mem).resolve_left e),Nat.add_assoc]

private theorem partition {α : Type} {n : Nat} (l : List α) (f : α → Fin n) :
    ((List.finRange n).map fun i => (l.filter fun j => decide (f j = i)).length).sum =
      l.length := by
  induction l with
  | nil => simp [List.map_const']
  | cons a l ih =>
    rw [List.length_cons,← ih]
    apply bump _ _ _ (f a) _ _ (List.nodup_finRange _) (List.mem_finRange _)
    · simp
    · intro j ne
      simp [ne]

theorem menu_mass (s : State x) (a : Player x) :
    mass ((row x s).moves a) = (x.game.jointProfiles s).length := by
  simp only [mass,row,List.map_map,Function.comp_def,proposal,List.length_map]
  exact partition (x.game.jointProfiles s) (fun j => j a)

theorem weight (s : State x) :
    (row x s).weight = (x.game.memberships s).length := by
  simp only [Row.weight,menu_mass,List.map_const',List.sum_replicate_nat,List.length_finRange,
    FiniteCGS.length_jointProfiles,FiniteCGS.length_memberships]

private theorem enumerate {α : Type} (l : List α) :
    (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem memberships : (output x).memberships = x.game.membershipCount := by
  change ((List.finRange x.game.copies.length).map fun i =>
    (row x (project x i)).weight).sum = _
  simp only [weight,project,FiniteCGS.membershipCount]
  have h := congrArg (List.map (fun u => (x.game.memberships (x.game.toModel.project u)).length))
    (enumerate x.game.copies)
  rw [List.map_map] at h
  exact congrArg List.sum h

theorem size : Sets.size (output x) =
    x.states.val + x.game.transitionCount + x.game.membershipCount := by
  rw [Sets.size,Sets.count_eq _ (reduced x),memberships,← x.game.length_copies]
  rfl

/-- Normalizing any valid same-signature target still charges every player. -/
theorem signature (y : Source) (ok : y.Valid) :
    y.states.val + y.players.val ≤ Sets.size y := by
  exact Nat.add_le_add_left ((Sets.normalize y).players_le ((Sets.validity y).mpr ok)) _

end ATL.Encoding.Listed.Forward
