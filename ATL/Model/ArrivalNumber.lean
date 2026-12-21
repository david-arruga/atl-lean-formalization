import ATL.Model.ArrivalBudget

/-! A computable reference numbering. The search implementation fixes
the order for future refinements and carries no time guarantee. -/
namespace ATL.FiniteCGS
variable {k q p : Nat} (G : FiniteCGS k q p)

private theorem distinct_profiles {n : Nat} (d : Fin n → Nat) :
    (profiles d (fun a => List.finRange (d a))).Nodup := by
  induction n with
  | zero => simp [profiles]
  | succ n ih =>
    rw [profiles]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.Pairwise.map _ _ (ih (fun i => d i.succ))
      · intro x y ne e
        apply ne
        funext i
        exact congrFun e i.succ
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro a b ne x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrFun e 0)

theorem distinct_joint (s : Fin q) : (G.jointProfiles s).Nodup :=
  distinct_profiles _

theorem distinct_copies : G.copies.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ ?_ (List.nodup_finRange _), ?_, ?_⟩
  · intro a b ne h
    cases h
    exact ne rfl
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro s _
      apply List.Pairwise.map _ _ (G.distinct_joint s)
      intro j l ne e
      cases e
      exact ne rfl
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro s t ne x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      cases e
      exact ne rfl
  · intro x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    cases e

private def copyEq : DecidableEq G.toModel.Copy
  | .start s, .start t => decidable_of_iff (s = t) (by simp)
  | .start _, .hit _ _ => isFalse (by intro h; cases h)
  | .hit _ _, .start _ => isFalse (by intro h; cases h)
  | .hit s j, .hit t l => by
    by_cases e : s = t
    · subst t
      exact decidable_of_iff (∀ a, (j a).val = (l a).val)
        ⟨fun h => by rw [show j = l from funext fun a => Fin.ext (h a)],
         fun h => by cases h; exact fun _ => rfl⟩
    · exact isFalse (fun h => by cases h; exact e rfl)

abbrev CopyId := Fin G.copies.length

def number (u : G.toModel.Copy) : G.CopyId :=
  letI := G.copyEq
  ⟨G.copies.idxOf u, List.idxOf_lt_length_of_mem (G.mem_copies u)⟩

theorem lookup_number (u : G.toModel.Copy) : G.copies.get (G.number u) = u := by
  letI := G.copyEq
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (G.mem_copies u))

theorem number_lookup (i : G.CopyId) : G.number (G.copies.get i) = i := by
  letI := G.copyEq
  exact Fin.ext (G.distinct_copies.idxOf_getElem i.val i.isLt)

theorem number_inj {u v : G.toModel.Copy} (h : G.number u = G.number v) : u = v := by
  simpa only [lookup_number] using congrArg G.copies.get h

end ATL.FiniteCGS
