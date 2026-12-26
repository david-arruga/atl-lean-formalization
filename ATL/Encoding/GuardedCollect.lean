import ATL.Encoding.GuardedCompression

/-! Collect the mentioned actions for one player without copying any
prefix. Scanning the right child first and writing into a suffix retains
the original order, repeated values and out-of-menu occurrences. -/
namespace ATL.Encoding.Guarded.Compression
variable {k p q : Nat}

/-- Reserve four units per node for its tag, the player comparison,
the conditional and a possible cons. -/
def collectGuard (a : Fin k) : Guard k → List Nat → Bill (List Nat)
  | .top, ys => ⟨ys,4⟩
  | .atom b v, ys => ⟨if a = b then v :: ys else ys,4⟩
  | .neg g, ys =>
    let t := collectGuard a g ys
    ⟨t.out,t.cost + 4⟩
  | .conj g h, ys | .disj g h, ys =>
    let t := collectGuard a h ys
    let u := collectGuard a g t.out
    ⟨u.out,u.cost + t.cost + 4⟩

theorem collectGuard_out (a : Fin k) (g : Guard k) (ys : List Nat) :
    (collectGuard a g ys).out = literals a g ++ ys := by
  induction g generalizing ys with
  | atom b v =>
    by_cases h : a = b <;> simp [collectGuard,literals,h]
  | _ => simp [collectGuard,literals,List.append_assoc, *]

theorem collectGuard_cost (a : Fin k) (g : Guard k) (ys : List Nat) :
    (collectGuard a g ys).cost = 4 * g.size := by
  induction g generalizing ys <;>
    simp only [collectGuard,Guard.size,Nat.mul_add,Nat.mul_one, *]

/-- Charge the list test, the pair access and two units for the local
dispatch at each rule. The final nil costs one. -/
def collectRules (a : Fin k) : Rules k q → Bill (List Nat)
  | [] => ⟨[],1⟩
  | (g,_) :: xs =>
    let t := collectRules a xs
    let u := collectGuard a g t.out
    ⟨u.out,u.cost + t.cost + 4⟩

theorem collectRules_out (a : Fin k) (xs : Rules k q) :
    (collectRules a xs).out = listed a xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨g,i⟩ := z
    rw [collectRules,listed]
    simp only [collectGuard_out,ih]

theorem collectRules_cost (a : Fin k) (xs : Rules k q) :
    (collectRules a xs).cost = 4 * weight xs + 1 := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨g,i⟩ := z
    simp only [collectRules,weight,collectGuard_cost,ih]
    omega

def gather (r : Program k q) (a : Fin k) :=
  let t := collectRules a r.rules
  (⟨t.out,t.cost+1⟩ : Bill (List Nat))

theorem gather_out (r : Program k q) (a : Fin k) :
    (gather r a).out = mentions r a := collectRules_out a r.rules

theorem gather_cost (r : Program k q) (a : Fin k) :
    (gather r a).cost ≤ 12 * formulaSize r := by
  have b := weight_le r.rules
  simp only [gather,collectRules_cost,formulaSize]
  omega

/-- The extra unit is one indexed menu access. -/
def fetch (r : Row k p q) (a : Fin k) : Bill (List (Fin (r.menus a).val)) :=
  let t := gather r.program a
  let u := compress (r.menus a) t.out
  ⟨u.out,t.cost + u.cost + 1⟩

theorem fetch_out (r : Row k p q) (a : Fin k) :
    (fetch r a).out = menu r a := by
  simp only [fetch,gather_out,menu,reps]

theorem fetch_cost (r : Row k p q) (a : Fin k) :
    (fetch r a).cost ≤ 64 * (formulaSize r.program + 1)^2 := by
  have b := gather_cost r.program a
  have u : (mentions r.program a).length ≤ formulaSize r.program :=
    Nat.le_trans (local_le (fun j => (mentions r.program j).length) a) (mentions_le r.program)
  have v := Nat.le_trans (compress_cost (r.menus a) (mentions r.program a))
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right u 1) 2))
  have w : formulaSize r.program+1 ≤ (formulaSize r.program+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [fetch,gather_out]
  omega

end ATL.Encoding.Guarded.Compression
