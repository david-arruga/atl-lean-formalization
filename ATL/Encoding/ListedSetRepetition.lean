import ATL.Encoding.ListedSetSize

namespace ATL.Encoding.Listed.Sets.Repetition

/-- m extra copies of the only move and n extra occurrences of its only state. -/
def row (m n : Nat) : Row 1 1 1 where
  labels := #v[true]
  moves _ := List.replicate (m+1) (List.replicate (n+1) 0)
  positive _ := by simp

def exampleGame (m n : Nat) : Source where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨1,by decide⟩
  start := 0
  rows _ := row m n
  formula := .atom 0

theorem valid (m n : Nat) : (exampleGame m n).Valid := by
  change ∀ _ : Fin 1, (row m n).Valid
  intro s j
  refine ⟨0,fun t => ⟨fun _ => Subsingleton.elim _ _,?_⟩⟩
  rintro rfl a
  have h := List.get_mem ((row m n).moves a) (j a)
  unfold Row.allows
  have e := (List.mem_replicate.mp h).2
  rw [e]
  simp

theorem single_support (n : Nat) :
    support (List.replicate (n+1) (0 : Fin 1)) = [0] := by
  simp [support,List.finRange_succ,List.mem_replicate]

theorem single_menu (m n : Nat) :
    moves (List.replicate (m+1) (List.replicate (n+1) (0 : Fin 1))) = [[0]] := by
  induction m with
  | zero => simp [moves,single_support]
  | succ m ih => rw [List.replicate_succ,moves,ih,single_support]; simp

theorem constant_size (m n : Nat) : size (exampleGame m n) = 2 := by
  change 1 + (mass (moves (List.replicate (m+1)
    (List.replicate (n+1) (0 : Fin 1)))) + 0 + 0) = 2
  rw [single_menu]
  rfl

theorem counts (m n : Nat) :
    (exampleGame m n).menuEntries = m+1 ∧
    (exampleGame m n).memberships = (m+1)*(n+1) := by
  change ((row m n).moves 0).length + 0 + 0 = _ ∧ mass ((row m n).moves 0) + 0 + 0 = _
  simp [row,mass,List.sum_replicate_nat]

theorem bits (m n : Nat) :
    modelBits (exampleGame m n) = 5 + 2*(m+1) + (m+1)*(n+1)*2 := by
  rw [modelBits,(counts m n).1,(counts m n).2]
  rfl

theorem transitions (m n : Nat) : (exampleGame m n).target.game.transitionCount = m+1 := by
  rw [GameBounds.count_eq]
  change 1 * ((row m n).moves 0).length + 0 = _
  simp [row]

theorem unbounded (f : Nat → Nat) :
    ∃ x : Source, x.Valid ∧ size x = 2 ∧ f (size x) < modelBits x ∧
      f (size x) < x.target.game.transitionCount := by
  refine ⟨exampleGame (f 2) 0,valid _ _,constant_size ..,?_⟩
  rw [constant_size,bits,transitions]
  omega

theorem identifiers (f : Nat → Nat) :
    ∃ x : Source, x.Valid ∧ size x = 2 ∧ x.menuEntries = 1 ∧
      x.target.game.transitionCount = 1 ∧ f (size x) < modelBits x := by
  refine ⟨exampleGame 0 (f 2),valid _ _,constant_size ..,(counts ..).1,transitions ..,?_⟩
  rw [constant_size,bits]
  omega

end ATL.Encoding.Listed.Sets.Repetition
