import ATL.Encoding.GuardedChoicesGame
import ATL.Encoding.ListedSetRepetition

/-! Exact storage for listed ATS to guarded tables. A rule for each
destination stores one conjunction per player and a disjunction for
each matching menu position. Repeated states in a single proposal never
add gates. Repeated menu positions still have their own indices. -/
namespace ATL.Encoding.Guarded.FromATS
variable {k p q : Nat}

private theorem sum_add_eq (f g : Fin q → Nat) :
    sum (fun t => f t + g t) = sum f + sum g := by
  unfold sum
  induction List.finRange q with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,List.sum_cons]; omega

private theorem sum_scale_eq (c : Nat) (f : Fin q → Nat) :
    sum (fun t => c*f t) = c*sum f := by
  unfold sum
  induction List.finRange q with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_const_eq (c : Nat) :
    sum (fun _ : Fin q => c) = q*c := by
  rw [sum,List.map_const',List.length_finRange,List.sum_replicate_nat]

private theorem hits (x : List (Fin q)) :
    sum (fun t => if t ∈ x then 2 else 0) = 2*(Listed.Sets.support x).length := by
  unfold sum Listed.Sets.support
  induction List.finRange q with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t ∈ x <;> simp [h,ih] <;> omega

private theorem options_delta (a : Fin k) (t : Fin q) (x : List (Fin q))
    (xs : List (List (Fin q))) (i : Nat) :
    (options a t (x :: xs) i).out.size =
      (if t ∈ x then 2 else 0) + (options a t xs (i+1)).out.size := by
  simp only [options,Listed.probe_spec]
  by_cases h : t ∈ x <;> simp [h,Guard.size] <;> omega

/-- Each hit adds one action test and one disjunction. An empty
disjunction contributes a negated truth constant per destination. -/
theorem options_total_size (a : Fin k) (xs : List (List (Fin q))) (i : Nat) :
    sum (fun t => (options a t xs i).out.size) =
      2*Listed.mass (xs.map Listed.Sets.support) + 2*q := by
  induction xs generalizing i with
  | nil =>
    simp only [options,Guard.size,sum_const_eq,Listed.mass,List.map_nil,List.sum_nil]
    omega
  | cons x xs ih =>
    simp only [options_delta]
    rw [sum_add_eq,hits,ih]
    simp only [Listed.mass,List.map_cons,List.sum_cons]
    omega

variable (r : Listed.Row k p q)

/-- Memberships after removing duplicate destinations locally,
without identifying equal proposals at different menu positions. -/
def rowHits :=
  sum fun a => Listed.mass ((r.moves a).map Listed.Sets.support)

theorem guard_total_size (as : List (Fin k)) :
    sum (fun t => (guard r t as).out.size) =
      2*(as.map fun a => Listed.mass ((r.moves a).map Listed.Sets.support)).sum +
      q*(3*as.length+1) := by
  induction as with
  | nil => simp only [guard,Guard.size,sum_const_eq,List.map_nil,List.sum_nil,List.length_nil]; omega
  | cons a as ih =>
    simp only [guard,Guard.size]
    rw [sum_add_eq,sum_const_eq,sum_add_eq,options_total_size,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    omega

theorem program_exact_size (s : Fin q) :
    (compile r s).out.size = 2*rowHits r + q*(3*k+2) + 2 := by
  have aux (ts : List (Fin q)) :
      weight (ts.map fun t => ((guard r t (List.finRange k)).out,t)) =
        (ts.map fun t => (guard r t (List.finRange k)).out.size + 1).sum := by
    induction ts <;> simp [weight, *]
  rw [Program.size,compile_order,aux]
  change sum (fun t => (guard r t (List.finRange k)).out.size + 1) + 2 = _
  rw [sum_add_eq,guard_total_size,sum_const_eq,List.length_finRange]
  unfold rowHits sum
  simp only [Nat.mul_succ]
  omega

variable (x : Listed.Source)

def totalHits := sum fun s => rowHits (x.rows s)

/-- Exact stored size in the guarded measure, including menu entries
unused by a successful profile and all unconditional fallbacks. -/
theorem output_exact :
    outputSize x.rows =
      x.states.val*(3+x.players.val+x.states.val*(3*x.players.val+2)) +
      x.menuEntries + 2*totalHits x := by
  have rowSize (s : Fin x.states.val) :
      ToExplicit.mass (output x.rows s) =
        (2+x.players.val+x.states.val*(3*x.players.val+2)) +
        Listed.choices (x.rows s).menus + 2*rowHits (x.rows s) := by
    rw [output_eq]
    simp only [ToExplicit.mass,row,program_exact_size]
    omega
  simp only [outputSize,rowSize]
  rw [sum_add_eq,sum_scale_eq,sum_add_eq,sum_const_eq]
  change x.states.val + (x.states.val*_ + x.menuEntries + 2*totalHits x) = _
  rw [Nat.mul_add x.states.val, Nat.mul_add x.states.val 2, Nat.mul_add x.states.val (3+x.players.val),
    Nat.mul_add x.states.val 3]
  omega

open Listed.Sets

theorem totalHits_le : totalHits x ≤ x.memberships := by
  apply GameBounds.sum_mono
  intro s
  apply GameBounds.sum_mono
  intro a
  unfold Listed.mass
  rw [List.map_map]
  apply GameBounds.sum_mono
  intro y
  exact (distinct y).length_le_of_subset (fun t h => (member t y).mp h)

theorem totalHits_eq (h : Reduced x) : totalHits x = x.memberships := by
  unfold totalHits rowHits sum Listed.Source.memberships Listed.Source.total Listed.Row.weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold Listed.mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun y hy => cardinal y ((h s a).1 y hy)

/-- The formula for reduced listings requires no validity assumption. -/
theorem output_reduced (h : Reduced x) :
    outputSize x.rows =
      x.states.val*(3+x.players.val+x.states.val*(3*x.players.val+2)) +
      x.menuEntries + 2*cardinalities x := by
  rw [output_exact,totalHits_eq x h,count_eq x h]

/-- At fixed state and player counts the output grows at most linearly
with the number of input memberships on valid listings. -/
theorem output_linear (ok : x.Valid) :
    outputSize x.rows ≤
      x.states.val*(3+x.players.val+x.states.val*(3*x.players.val+2)) +
      3*x.memberships := by
  rw [output_exact]
  have := x.menu_bound ok
  have := totalHits_le x
  omega

theorem repeated_output (m n : Nat) :
    outputSize (Repetition.exampleGame m n).rows = 12 + 3*m := by
  have h : totalHits (Repetition.exampleGame m n) = m+1 := by
    change Listed.mass ((List.replicate (m+1)
      (List.replicate (n+1) (0 : Fin 1))).map support) + 0 + 0 = _
    simp [Listed.mass,Repetition.single_support,List.sum_replicate_nat]
  rw [output_exact,h,(Repetition.counts m n).1]
  simp only [Repetition.exampleGame,Nat.one_mul]
  omega

/-- Duplicating the sole move forces arbitrarily many stored indices
in this compiler despite constant set size. -/
theorem unbounded_output (f : Nat → Nat) :
    ∃ y : Listed.Source, y.Valid ∧ size y = 2 ∧ f (size y) < outputSize y.rows := by
  refine ⟨Repetition.exampleGame (f 2) 0,Repetition.valid _ _,
    Repetition.constant_size ..,?_⟩
  rw [Repetition.constant_size,repeated_output]
  omega

end ATL.Encoding.Guarded.FromATS
