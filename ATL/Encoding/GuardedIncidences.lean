import ATL.Encoding.GuardedChoicesGame
import ATL.Encoding.ListedSetRepetition

/-! LMO08 Theorem 4.2(6). The destination scans in this compiler
give a product bound in the numbers of states and proposal memberships.
The lower bound concerns this implementation and its word charges only.
The exact count also applies before validation or deduplication. -/
namespace ATL.Encoding.Guarded.FromATS
variable {k p q : Nat} (r : Listed.Row k p q)

theorem rules_exact (ts : List (Fin q)) :
    (rules r (List.finRange k) ts).cost =
      ts.length * (3*r.weight + 8*Listed.choices r.menus + 6*k + 5) + 1 := by
  induction ts with
  | nil => simp [rules]
  | cons t ts ih =>
    rw [rules,List.length_cons,Nat.succ_mul]
    simp only [guard_cost,List.length_finRange,ih,Listed.Row.weight,Listed.choices]
    omega

theorem package_exact (s : Fin q) :
    (package r s).cost =
      q * (3*r.weight + 8*Listed.choices r.menus + 6*k + 8) +
      2*Listed.choices r.menus + 9*k + 10 := by
  simp only [package,compile,counts_cost,indices_spec,rules_exact,List.length_finRange,
    Nat.mul_add,Nat.mul_comm q 8,Nat.mul_comm q 5]
  omega

variable (x : Listed.Source)

/-- Count the destination scans, the traversal of all menus and
the outer batch. Multiplicities are charged at both list levels. -/
theorem build_exact :
    (build x.rows).cost =
      x.states.val * (3*x.memberships + 8*x.menuEntries +
        6*(x.states.val*x.players.val) + 8*x.states.val) +
      2*x.menuEntries + 9*(x.states.val*x.players.val) + 14*x.states.val + 2 := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => (package (x.rows s) s).cost).sum =
        x.states.val * (3*(ss.map fun s => (x.rows s).weight).sum +
          8*(ss.map fun s => Listed.choices (x.rows s).menus).sum +
          6*(ss.length*x.players.val) + 8*ss.length) +
        2*(ss.map fun s => Listed.choices (x.rows s).menus).sum +
        9*(ss.length*x.players.val) + 10*ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,package_exact,ih]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_succ,
        Nat.mul_add]
      omega
  rw [build,batch_cost,sum,aux,List.length_finRange]
  unfold Listed.Source.memberships Listed.Source.menuEntries Listed.Source.total
  omega

/-- All input occurrences count, even for syntactically repeated sets. -/
theorem occurrence_product (ok : x.Valid) :
    3*(x.states.val*x.memberships) ≤ (build x.rows).cost ∧
    (build x.rows).cost ≤ 52*(x.states.val*x.memberships) := by
  have a : x.states.val*x.players.val ≤ x.menuEntries :=
    Listed.Wire.Pull.Radix.pairs_le_choices x
  have b := x.menu_bound ok
  have c := Nat.le_mul_of_pos_right x.states.val x.players.property
  have d := x.states.property
  have e := Nat.le_mul_of_pos_left x.memberships d
  rw [build_exact]
  constructor
  · rw [Nat.mul_left_comm 3]
    have h := Nat.mul_le_mul_left x.states.val (show 3*x.memberships ≤
      3*x.memberships + 8*x.menuEntries + 6*(x.states.val*x.players.val) + 8*x.states.val by omega)
    omega
  · have h := Nat.mul_le_mul_left x.states.val (show
      3*x.memberships + 8*x.menuEntries + 6*(x.states.val*x.players.val) + 8*x.states.val ≤
      25*x.memberships by omega)
    rw [Nat.mul_left_comm x.states.val 25] at h
    omega

/-- On reduced inputs the same two-sided estimate uses the set measure
of the paper. Neither validation nor normalization is part of the build. -/
theorem cardinality_product (ok : x.Valid) (h : Listed.Sets.Reduced x) :
    outputSize x.rows ≤ (build x.rows).cost ∧
    3*(x.states.val*Listed.Sets.cardinalities x) ≤ (build x.rows).cost ∧
    (build x.rows).cost ≤ 52*(x.states.val*Listed.Sets.cardinalities x) := by
  rw [Listed.Sets.count_eq x h]
  exact ⟨build_size x.rows,occurrence_product x ok⟩

open Listed.Sets

/-- This covers only the build performed on an already normalized
table. The source of the bisimulation is still the original ATS. -/
theorem normalized_product (ok : x.Valid) :
    (x.system ok).toModel.AlternatingBisimulation (compiledGame (normalize x)).toModel Eq ∧
    3*(x.states.val*cardinalities x) ≤ (build (normalize x).rows).cost ∧
    (build (normalize x).rows).cost ≤ 52*(x.states.val*cardinalities x) := by
  have v := (validity x).mpr ok
  rw [same_model _ v]
  exact ⟨bisim x ok,occurrence_product _ v⟩

/-- One player, one state and one distinct move. Extra occurrences of
that state increase only the scan charge. -/
theorem repeated_cost (n : Nat) :
    (build (Repetition.exampleGame 0 n).rows).cost = 52 + 3*n := by
  rw [build_exact,(Repetition.counts 0 n).1,(Repetition.counts 0 n).2]
  simp only [Repetition.exampleGame,Nat.one_mul]
  omega

/-- The compiler on raw listings has no bound in set size alone,
even at one menu entry and on valid inputs. -/
theorem unbounded_build (f : Nat → Nat) :
    ∃ y : Listed.Source, y.Valid ∧ size y = 2 ∧ y.menuEntries = 1 ∧
      f (size y) < (build y.rows).cost := by
  refine ⟨Repetition.exampleGame 0 (f 2),Repetition.valid _ _,
    Repetition.constant_size ..,(Repetition.counts ..).1,?_⟩
  rw [Repetition.constant_size,repeated_cost]
  omega

end ATL.Encoding.Guarded.FromATS
