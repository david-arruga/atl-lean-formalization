import ATL.Encoding.GuardedSetRows
import ATL.Encoding.GuardedIncidences
import ATL.Encoding.GuardedOutputSize

/-! Compose duplicate removal with the guarded compiler on a listed
ATS. Each row is normalized once, consumed by package and then dropped.
Only the final guarded table survives. Validation is a precondition for
the semantic and product estimates, not an operation of this pass. -/
namespace ATL.Encoding.Guarded.FromATS.Canonical
open Listed.Sets
variable (x : Listed.Source)

/-- Fuse the two stages so there is just one outer batch traversal. -/
def entry (s : Fin x.states.val) :
    Bill (Entry x.players.val x.atoms.val x.states.val) :=
  let v := prepare (x.rows s)
  let t := package v.out s
  ⟨t.out,v.cost+t.cost⟩

def generate := batch (entry x)

theorem generate_out :
    (generate x).out = (build (normalize x).rows).out := by
  simp only [generate,batch_out,entry,prepare_out,build,normalize]

theorem generate_length : (generate x).out.length = x.states.val := by
  rw [generate_out]
  exact build_length _

def read := readRows (generate x).out (generate_length x)

theorem read_eq : read x = output (normalize x).rows := by
  unfold read output
  congr 1
  exact generate_out x

def result := game x.players.property fun s => (read x s).expand

/-- All original states and all states in the resulting table are
covered by the identity relation. -/
theorem correct (ok : x.Valid) :
    (x.system ok).toModel.AlternatingBisimulation (result x).toModel Eq := by
  rw [result,read_eq]
  exact (normalized_product x ok).1

theorem satisfies (ok : x.Valid) (f : Formula (Fin x.players.val) (Fin x.atoms.val))
    (s : Fin x.states.val) :
    (x.system ok).toModel.Satisfies f s ↔ (result x).toModel.Satisfies f s :=
  (correct x ok).satisfies_iff f (s := s) rfl

def storage := x.states.val + sum fun s => ToExplicit.mass (read x s)

theorem storage_exact :
    storage x =
      x.states.val*(3+x.players.val+x.states.val*(3*x.players.val+2)) +
      (normalize x).menuEntries + 2*cardinalities x := by
  rw [storage,read_eq]
  change outputSize (normalize x).rows = _
  rw [output_exact,totalHits_eq _ (reduced x)]
  rfl

/-- Use only the size of the family of sets at each state and player,
irrespective of how often the input listed any member or move. -/
theorem storage_bound (ok : x.Valid) :
    storage x ≤ 12*(x.states.val*cardinalities x) := by
  have a : x.states.val*x.players.val ≤ (normalize x).menuEntries :=
    Listed.Wire.Pull.Radix.pairs_le_choices (normalize x)
  have b : (normalize x).menuEntries ≤ cardinalities x :=
    (normalize x).menu_bound ((validity x).mpr ok)
  have c := Nat.le_mul_of_pos_right x.states.val x.players.property
  have d := Nat.le_mul_of_pos_left (cardinalities x) x.states.property
  have e := Nat.mul_le_mul_left x.states.val (show
    x.states.val*(3*x.players.val+2) ≤ 5*cardinalities x by
      rw [Nat.mul_add,Nat.mul_left_comm x.states.val 3,Nat.mul_comm x.states.val 2]
      omega)
  rw [Nat.mul_left_comm x.states.val 5] at e
  rw [storage_exact,Nat.mul_add x.states.val (3+x.players.val),Nat.mul_add x.states.val 3,
    Nat.mul_comm x.states.val 3]
  omega

/-- Only preprocessing, including array construction at every state. -/
def overhead := sum fun s => (prepare (x.rows s)).cost

theorem overhead_exact :
    overhead x =
      x.states.val*(3*x.memberships + 19*x.menuEntries) +
      14*x.menuEntries + 10*(x.states.val*x.players.val) + 8*x.states.val := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => (prepare (x.rows s)).cost).sum =
        x.states.val*(3*(ss.map fun s => (x.rows s).weight).sum +
          19*(ss.map fun s => Listed.choices (x.rows s).menus).sum) +
        14*(ss.map fun s => Listed.choices (x.rows s).menus).sum +
        10*(ss.length*x.players.val) + 8*ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,prepare_cost,ih]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
      omega
  rw [overhead,sum,aux,List.length_finRange]
  rfl

theorem generate_cost :
    (generate x).cost = overhead x + (build (normalize x).rows).cost := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => (entry x s).cost).sum =
        (ss.map fun s => (prepare (x.rows s)).cost).sum +
        (ss.map fun s => (package ((normalize x).rows s) s).cost).sum := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp only [List.map_cons,List.sum_cons,entry,prepare_out,normalize]
      omega
  rw [generate,batch_cost,sum,aux,build,batch_cost,overhead]
  simp only [sum,normalize]
  omega

theorem overhead_bound (ok : x.Valid) :
    3*(x.states.val*x.memberships) ≤ overhead x ∧
    overhead x ≤ 54*(x.states.val*x.memberships) := by
  have a : x.states.val*x.players.val ≤ x.menuEntries :=
    Listed.Wire.Pull.Radix.pairs_le_choices x
  have b := x.menu_bound ok
  have c := Nat.le_mul_of_pos_right x.states.val x.players.property
  have d := Nat.le_mul_of_pos_left x.memberships x.states.property
  have e := Nat.mul_le_mul_left x.states.val b
  rw [overhead_exact,Nat.mul_add x.states.val,Nat.mul_left_comm x.states.val 3,
    Nat.mul_left_comm x.states.val 19]
  omega

/-- The scan is priced in raw memberships. Only the guard phase is
priced in actual set cardinalities. -/
theorem total_bound (ok : x.Valid) :
    3*(x.states.val*x.memberships) + 3*(x.states.val*cardinalities x) ≤ (generate x).cost ∧
    (generate x).cost ≤ 54*(x.states.val*x.memberships) + 52*(x.states.val*cardinalities x) ∧
    (generate x).cost ≤ 106*(x.states.val*x.memberships) := by
  obtain ⟨a,b⟩ := overhead_bound x ok
  obtain ⟨c,d⟩ := (normalized_product x ok).2
  have e := Nat.mul_le_mul_left x.states.val (count_le x)
  rw [generate_cost]
  omega

private theorem repeated_rows (m n : Nat) :
    (normalize (Repetition.exampleGame m n)).rows = (Repetition.exampleGame 0 0).rows := by
  funext s
  simp only [normalize,Repetition.exampleGame,clean,Repetition.row,Listed.Row.mk.injEq,true_and]
  funext a
  rw [Repetition.single_menu]
  rfl

/-- Every input in the one-player repetition family gives literally
the same output, including row order, guards and menu counts. -/
theorem repeated_table (m n : Nat) :
    (generate (Repetition.exampleGame m n)).out =
      (build (Repetition.exampleGame 0 0).rows).out := by
  rw [generate_out,repeated_rows]
  rfl

theorem repeated_cost (m n : Nat) :
    (generate (Repetition.exampleGame m n)).cost =
      3*((m+1)*(n+1)) + 33*(m+1) + 70 := by
  rw [generate_cost,repeated_rows]
  change overhead (Repetition.exampleGame m n) + 52 = _
  rw [overhead_exact,
    (Repetition.counts m n).1,(Repetition.counts m n).2]
  simp only [Repetition.exampleGame,Nat.one_mul]
  omega

/-- Neither the final storage size nor the set size bounds the time
this pass spends on repeated input occurrences. -/
theorem unbounded_total (f : Nat → Nat) :
    ∃ y : Listed.Source, y.Valid ∧ size y = 2 ∧ storage y = 12 ∧
      f (size y) < (generate y).cost := by
  refine ⟨Repetition.exampleGame 0 (f 2),Repetition.valid _ _,
    Repetition.constant_size ..,?_,?_⟩
  · rw [storage,read_eq]
    change outputSize (normalize (Repetition.exampleGame 0 (f 2))).rows = _
    rw [repeated_rows]
    rfl
  · rw [Repetition.constant_size,repeated_cost]
    omega

end ATL.Encoding.Guarded.FromATS.Canonical
