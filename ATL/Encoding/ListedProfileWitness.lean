import ATL.Encoding.ListedProfileBudget

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

/-- One legal move for each player, one joint profile and one state. -/
def singletonRow (k : Nat) : Row k 1 1 where
  labels := #v[true]
  moves _ := [[0]]
  positive _ := by decide

def single (n : Nat) : Source where
  players := ⟨n+1,Nat.succ_pos _⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := singletonRow (n+1)
  formula := .atom 0

theorem single_valid (n : Nat) : (single n).Valid := by
  change ∀ _ : Fin 1, (singletonRow (n+1)).Valid
  intro s j
  refine ⟨0,fun t => ⟨fun _ => Subsingleton.elim _ _,?_⟩⟩
  rintro rfl a
  have all : ∀ i : Fin 1, (0 : Fin 1) ∈ ([[0]] : List (List (Fin 1))).get i := by
    intro i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  exact all (j a)

theorem one_entry (k : Nat) : entries (singletonRow k).menus = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries]
    change entries (singletonRow k).menus * 1 = _
    rw [ih]

theorem single_count (n : Nat) : profiles (prefixOf (single n)) = 1 := by
  change entries (singletonRow (n+1)).menus + 0 = 1
  exact one_entry _

theorem single_size (n : Nat) : (encode (single n)).length = 6*(n+1)+11 := by
  have h : (single n).menuEntries = n+1 := by
    change Listed.choices (singletonRow (n+1)).menus + 0 = _
    simp [Listed.choices,Row.menus,singletonRow,List.map_const',List.sum_replicate_nat]
  have v : (single n).memberships = n+1 := by
    change (singletonRow (n+1)).weight + 0 = _
    simp [Row.weight,singletonRow,mass,List.map_const',List.sum_replicate_nat]
  rw [Wire.length,h,v]
  change n+1+1+(1+1)+(1+1)+1+4 + 1*(1+(n+1)) + 2*(n+1)+(n+1)*(1+1) = _
  omega

theorem single_cost (n : Nat) :
    projections .cursor (single n) = n+1 ∧
    2*projections .restart (single n) = (n+1)*(n+2) := by
  rw [restart_formula,projections_eq,single_count,Nat.one_mul]
  exact ⟨rfl,rfl⟩

theorem single_nodes (n : Nat) : nodes (single n) = n+1 := by
  have h (k : Nat) : (build (singletonRow k).menus).actions = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [build]
      change (build (singletonRow k).menus).actions +
        (expand (build (singletonRow k).menus).items (List.finRange 1)).2 = _
      rw [ih,expand_eq]
      simp [List.finRange_succ,count,one_entry]
  exact h _

theorem no_linear_restart (C : Nat) :
    ∃ x : Source, x.Valid ∧ C * (encode x).length < projections .restart x := by
  refine ⟨single (20*C),single_valid _,?_⟩
  rw [single_size]
  have h := (single_cost (20*C)).2
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at h ⊢
  rw [Nat.mul_left_comm C 6, Nat.mul_left_comm C 20]
  rw [Nat.mul_left_comm C 20] at h
  omega

end ATL.Encoding.Listed.Wire.Pull.Path
