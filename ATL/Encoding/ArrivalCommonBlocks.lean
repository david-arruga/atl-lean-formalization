import ATL.Encoding.ArrivalCommonRestrictedCost

/-! Direct generation by contiguous destination intervals. No profiles are
constructed by the interval enumerator. The rank comparison is a proof. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Blocks

variable {k : Nat}

/-- Numbers of earlier and later choices, with empty product one. -/
def before : {k : Nat} → Menus k → Fin k → Nat
  | 0, _, a => Fin.elim0 a
  | _+1, d, a => Fin.cases 1 (fun b => (d 0).val * before (tailMenus d) b) a

def after : {k : Nat} → Menus k → Fin k → Nat
  | 0, _, a => Fin.elim0 a
  | _+1, d, a => Fin.cases (entries (tailMenus d)) (after (tailMenus d)) a

theorem factor (d : Menus k) (a : Fin k) :
    entries d = before d a * ((d a).val * after d a) := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    cases a using Fin.cases with
    | zero => simp [entries,before,after,Nat.mul_comm]
    | succ b =>
      rw [entries,ih (tailMenus d) b,Nat.mul_comm]
      simp only [before,after,Fin.cases_succ,Nat.mul_assoc]
      rfl

/-- Each prefix contributes one interval of length w, separated from
the next start by t. Only these intervals are visited. -/
def runs (z n t w : Nat) :=
  (List.range n).flatMap fun p => List.range' (z + p*t) w

private theorem chunks (n m : Nat) :
    List.range (n*m) = (List.range n).flatMap fun j =>
      (List.range m).map (j*m + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

private theorem digits (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem group (z n m t w : Nat) :
    runs z (n*m) t w = (List.finRange n).flatMap fun j =>
      runs (z + j.val*(m*t)) m t w := by
  unfold runs
  rw [chunks,List.flatMap_assoc,← digits n,List.flatMap_map]
  simp only [List.flatMap_map,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem adjacent (z n w : Nat) : runs z n w w = List.range' z (n*w) := by
  induction n with
  | zero => simp [runs]
  | succ n ih =>
    rw [runs,List.range_succ,List.flatMap_append]
    change runs z n w w ++ (List.range' (z+n*w) w ++ []) = _
    rw [ih,List.append_nil,Nat.succ_mul]
    simp [← List.range'_append_1]

theorem all_ranks (d : Menus k) (z : Nat) :
    (fullProfiles d).map (fun j => z + ProfileRank.rank d j) =
      List.range' z (entries d) := by
  induction k generalizing z with
  | zero => simp [fullProfiles,FiniteCGS.profiles,ProfileRank.rank,entries]
  | succ k ih =>
    rw [fullProfiles_succ,List.map_flatMap,entries,Nat.mul_comm,← adjacent,runs,
      ← digits,List.flatMap_map]
    apply congrArg (fun f => (List.finRange (d 0).val).flatMap f)
    funext c
    rw [List.map_map]
    simp only [Function.comp_def,ProfileRank.rank,← Nat.add_assoc]
    exact ih (tailMenus d) (z + c.val * entries (tailMenus d))

def indices (d : Menus k) (a : Fin k) (i : Fin (d a).val) (z : Nat) :=
  runs (z + i.val * after d a) (before d a) ((d a).val * after d a) (after d a)

theorem ranks (d : Menus k) (a : Fin k) (i : Fin (d a).val) (z : Nat) :
    (fiber d a i).map (fun j => z + ProfileRank.rank d j) = indices d a i z := by
  induction k generalizing z with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [fiber,Fin.cases_zero,List.map_map,Function.comp_def,ProfileRank.rank,
        ← Nat.add_assoc,indices,before,after,runs,List.range_succ,List.range_zero,
        List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.zero_mul,Nat.add_zero]
      exact all_ranks (tailMenus d) (z + i.val * entries (tailMenus d))
    | succ b =>
      simp only [fiber,Fin.cases_succ,List.map_flatMap,indices,before,after]
      rw [group]
      apply congrArg (fun f => (List.finRange (d 0).val).flatMap f)
      funext c
      simp only [List.map_map,Function.comp_def,ProfileRank.rank,← Nat.add_assoc]
      have h := ih (tailMenus d) b i (z + c.val * entries (tailMenus d))
      unfold indices at h
      rw [Nat.add_right_comm z]
      erw [← factor (tailMenus d) b]
      exact h

theorem first (d : Menus (k+1)) (i : Fin (d 0).val) (z : Nat) :
    indices d 0 i z = List.range' (z + i.val * entries (tailMenus d)) (entries (tailMenus d)) := by
  simp [indices,before,after,runs,List.range_succ]

theorem last_width (d : Menus (k+1)) : after d (Fin.last k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change after d (Fin.last k).succ = _
    rw [after,Fin.cases_succ]
    exact ih _

theorem last (d : Menus (k+1)) (i : Fin (d (Fin.last k)).val) (z : Nat) :
    indices d (Fin.last k) i z = (List.range (before d (Fin.last k))).map
      (fun p => z + i.val + p * (d (Fin.last k)).val) := by
  simp only [indices,last_width,Nat.mul_one,runs]
  generalize List.range _ = l
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.flatMap_cons,ih]; rfl

theorem singleton (d : Menus k) (a : Fin k) (i : Fin (d a).val)
    (one : (d a).val = 1) (z : Nat) : indices d a i z = List.range' z (entries d) := by
  have e : i.val = 0 := by omega
  rw [indices,e,Nat.zero_mul,Nat.add_zero,one,Nat.one_mul,adjacent,factor d a,one,Nat.one_mul]

theorem count (d : Menus k) (a : Fin k) (i : Fin (d a).val) (z : Nat) :
    (indices d a i z).length = before d a * after d a := by
  unfold indices runs
  rw [ProfileRank.length_fixed _ _ (after d a) (by simp),List.length_range]

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

def destinations := indices (x.rows s).menus a i (Direct.base x s)

theorem values : destinations x s a i = (cell x s a i).map Fin.val := by
  erw [destinations,← ranks (x.rows s).menus a i,cell,List.map_map]
  rfl

theorem bounded (j : Nat) (hj : j ∈ destinations x s a i) :
    j < x.game.copies.length := by
  rw [values] at hj
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
  exact v.isLt

def emit : List (Id x) :=
  (destinations x s a i).pmap (fun n h => (⟨n,h⟩ : Id x)) (bounded x s a i)

theorem emit_eq : emit x s a i = cell x s a i := by
  unfold emit
  apply List.ext_getElem
  · simp [values]
  intro j hj hk
  apply Fin.ext
  rw [List.getElem_pmap]
  simp [values]

end ATL.Encoding.Listed.Forward.Common.Restricted.Blocks
