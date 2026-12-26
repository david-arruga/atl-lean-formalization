import ATL.Satisfiability.TreeRequest
import ATL.Satisfiability.TreeWeightedRow

/-! The shared pair solver keeps every state comparison inside the
signed subformula bound. This includes the pending list, successors,
both approximants, and the final initial-state query. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Compare
variable {n p k : Nat} (hk : 0 < k) (f : InputFormula n p)

abbrev Position (n p : Nat) := Cell (Code n p)
abbrev Positions (n p : Nat) := List (Position n p)
abbrev Relation (n p k : Nat) := Table (Code n p) (k^n)

def Small (xs : List (Code n p)) :=
  xs.length ≤ (signed f).length ∧ ∀ x ∈ xs, x ∈ signed f

def Sound (x : Position n p) := Small f x.onSet ∧ Small f x.waitSet
def Pool (xs : Positions n p) :=
  xs.length ≤ 3 ^ (signed f).length ∧ ∀ x ∈ xs, Sound f x

theorem states_small : Small f (signed f) := ⟨Nat.le_refl _,fun _ h => h⟩

theorem start_sound : Sound f ⟨[(false,f)],[]⟩ := by
  have t : (false,f) ∈ signed f := by unfold signed; rw [subs.eq_def]; simp
  exact ⟨⟨List.length_pos_of_mem t,by simpa using t⟩,⟨Nat.zero_le _,by simp⟩⟩

theorem domain_pool : Pool f (data hk f).domain := by
  have h := (data hk f).domain_bound
  refine ⟨h.1,fun c m => ?_⟩
  have a := h.2 c m
  have b := Generate.included (List.mem_filter.mp m).1
  exact ⟨⟨a.1,a.2.2⟩,⟨a.2.1,fun x u => a.2.2 x (b.2 x u)⟩⟩

variable {f} in
theorem Pool.filter {xs : Positions n p} (b : Pool f xs) (g : Position n p → Bool) :
    Pool f (xs.filter g) :=
  ⟨Nat.le_trans (List.length_filter_le ..) b.1,fun x m => b.2 x (List.mem_filter.mp m).1⟩

theorem phase_pool (xs : Positions n p) (i : Nat) : Pool f ((data hk f).phases xs i) := by
  cases i <;> rw [Data.phases] <;> exact (domain_pool hk f).filter _

theorem round_pool (i : Nat) : Pool f ((data hk f).rounds i) := by
  induction i with
  | zero => exact domain_pool hk f
  | succ i ih => rw [Data.rounds]; exact ih.filter _

theorem send_sound (c : Position n p) (t : Relation n p k) (i : Dir n k) :
    Sound f ((data hk f).sendB c t i) := by
  have h := (data hk f).send_size c t i
  exact ⟨⟨h.1,fun _ m => (List.mem_filter.mp m).1⟩,⟨h.2,fun _ m => (List.mem_filter.mp m).1⟩⟩

/-- Match the generic Boolean solver's equality instance. -/
def has {X : Type} [DecidableEq X] (xs : List X) (x : X) := xs.contains x

theorem has_eq {X : Type} [DecidableEq X] [BEq X] [LawfulBEq X] (xs : List X) (x : X) :
    has xs x = xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [has,List.contains_iff_mem]

def findCost (n m h : Nat) := h * (codePrice n m + 1) + 1

variable {f} in
theorem find_spec {xs : List (Code n p)} (b : Small f xs) (q : Code n p) :
    Pays (findCode xs q) (has xs q) (findCost n f.decode.nodeCount (signed f).length) :=
  ⟨by rw [findCode_out,has_eq],Nat.le_trans (findCode_le b.2 q)
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ b.1))⟩

def subset (xs ys : List (Code n p)) := reduce true (findCode ys) xs

variable {f} in
theorem subset_spec {xs ys : List (Code n p)} (a : Small f xs) (b : Small f ys) :
    Pays (subset xs ys) (xs.all (has ys))
      (loop (signed f).length (findCost n f.decode.nodeCount (signed f).length)) :=
  all_spec a.1 (fun q _ => find_spec b q)

def same (c b : Position n p) :=
  join (join (subset c.onSet b.onSet) (subset b.onSet c.onSet))
    (join (subset c.waitSet b.waitSet) (subset b.waitSet c.waitSet))

def sameCost (n m h : Nat) :=
  let v := loop h (findCost n m h)
  (v+v+1) + (v+v+1) + 1

variable {f} in
theorem same_spec {c b : Position n p} (u : Sound f c) (v : Sound f b) :
    Pays (same c b) (Data.same c b) (sameCost n f.decode.nodeCount (signed f).length) :=
  ((subset_spec u.1 v.1).join (subset_spec v.1 u.1)).join
    ((subset_spec u.2 v.2).join (subset_spec v.2 u.2))

def lookup (xs : Positions n p) (c : Position n p) := reduce false (same c) xs
def lookupCost (n m h : Nat) := loop (3^h) (sameCost n m h)

variable {f} in
theorem lookup_spec {xs : Positions n p} {c : Position n p} (u : Pool f xs) (v : Sound f c) :
    Pays (lookup xs c) (Data.member xs c)
      (lookupCost n f.decode.nodeCount (signed f).length) :=
  any_spec u.1 (fun x h => same_spec v (u.2 x h))

def meet (xs ys : Positions n p) := keep (lookup ys) xs
def meetCost (n m h : Nat) := loop (3^h) (lookupCost n m h)

variable {f} in
theorem meet_spec {xs ys : Positions n p} (u : Pool f xs) (v : Pool f ys) :
    Pays (meet xs ys) (xs.filter (Data.member ys))
      (meetCost n f.decode.nodeCount (signed f).length) :=
  keep_spec u.1 (fun x h => lookup_spec v (u.2 x h))

end ATL.TreeAutomaton.Eval.Run
