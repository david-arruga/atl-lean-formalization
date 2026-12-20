import ATL.Encoding.ListedSetMenu

namespace ATL.Encoding.Listed.Sets
variable {k p q : Nat}

def clean (r : Row k p q) : Row k p q where
  labels := r.labels
  moves a := moves (r.moves a)
  positive a := by
    let x := (r.moves a).get ⟨0,r.positive a⟩
    exact List.length_pos_of_mem ((occurs _ (support x)).mpr
      (List.mem_map.mpr ⟨x,List.get_mem ..,rfl⟩))

def Represents (r s : Row k p q) :=
  ∀ a (i : Fin (r.menus a).val), ∃ j : Fin (s.menus a).val,
    ∀ t, r.allows a i t ↔ s.allows a j t

theorem forward (r : Row k p q) : Represents r (clean r) := by
  intro a i
  have h := (occurs (r.moves a) _).mpr (List.mem_map_of_mem (f := support)
    (List.get_mem (r.moves a) i))
  obtain ⟨j,e⟩ := List.mem_iff_get.mp h
  refine ⟨j,fun t => ?_⟩
  change t ∈ (r.moves a).get i ↔ t ∈ (moves (r.moves a)).get j
  rw [e,member]

theorem backward (r : Row k p q) : Represents (clean r) r := by
  intro a j
  have h := (occurs (r.moves a) _).mp (List.get_mem (moves (r.moves a)) j)
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨i,fun t => ?_⟩
  change t ∈ (moves (r.moves a)).get j ↔ t ∈ (r.moves a).get i
  rw [← e,member]

theorem valid_of {r s : Row k p q} (h : Represents r s) (ok : s.Valid) : r.Valid := by
  intro j
  let f := fun a => Classical.choose (h a (j a))
  obtain ⟨t,ht⟩ := ok f
  refine ⟨t,fun u => ?_⟩
  rw [← ht]
  exact forall_congr' (fun a => Classical.choose_spec (h a (j a)) u)

def normalize (x : Source) : Source := { x with rows := fun s => clean (x.rows s) }

theorem validity (x : Source) : (normalize x).Valid ↔ x.Valid :=
  ⟨fun h s => valid_of (forward _) (h s),fun h s => valid_of (backward _) (h s)⟩

def Reduced (x : Source) := ∀ s a, Simple ((x.rows s).moves a)

theorem reduced (x : Source) : Reduced (normalize x) := fun _ _ => simple_moves _

end ATL.Encoding.Listed.Sets
