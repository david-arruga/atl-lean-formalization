import Init

/-! A deterministic decision tree for indexed natural-number names.
The interpreter records every read, including repetitions, in order.
The next address may depend on the complete earlier history. Leaves
return an arbitrary result. Computation between reads is free. -/
namespace ATL.Encoding.Guarded.Probe
universe u

inductive Tree (n : Nat) (Y : Type u) where
  | leaf (y : Y)
  | read (i : Fin n) (next : Nat → Tree n Y)

variable {n : Nat} {Y : Type u}

def run (t : Tree n Y) (a : Fin n → Nat) : Y × List (Fin n) :=
  match t with
  | .leaf y => (y,[])
  | .read i next =>
    let r := run (next (a i)) a
    (r.1,i :: r.2)

/-- Agreement is required only on the addresses observed on the first input.
It then forces the same branch at every visited node of the other run. -/
theorem indistinguishable (t : Tree n Y) (a b : Fin n → Nat)
    (h : ∀ i ∈ (run t a).2, a i = b i) : run t a = run t b := by
  induction t with
  | leaf y => rfl
  | read i next ih =>
    have e : a i = b i := h i List.mem_cons_self
    have same := ih (a i) (fun j hj => h j (.tail _ hj))
    simp only [run,← e,same]

theorem necessary (t : Tree n Y) (a b : Fin n → Nat) (j : Fin n)
    (agree : ∀ i, i ≠ j → a i = b i)
    (diff : (run t a).1 ≠ (run t b).1) : j ∈ (run t a).2 := by
  by_cases h : j ∈ (run t a).2
  · exact h
  · apply False.elim
    apply diff
    apply congrArg Prod.fst
    exact indistinguishable t a b (fun i hi => agree i (fun e => h (e ▸ hi)))

def ordinary (i : Fin n) : Nat := i.val+1
def changed (j i : Fin n) : Nat := if i = j then 0 else i.val+1

/-- Distinguishing every single replacement by zero requires at least
n reads on the all-positive input, even with adaptive addresses. -/
theorem lower (t : Tree n Y)
    (h : ∀ j : Fin n, (run t ordinary).1 ≠ (run t (changed j)).1) :
    n ≤ (run t ordinary).2.length := by
  have sub : List.finRange n ⊆ (run t ordinary).2 := by
    intro j _
    apply necessary t ordinary (changed j) j _ (h j)
    intro i ne
    simp [ordinary,changed,ne]
  simpa only [List.length_finRange] using (List.nodup_finRange n).length_le_of_subset sub

/-- A matching scan for the question whether zero is present. -/
def scan : List (Fin n) → Tree n Bool
  | [] => .leaf false
  | i :: is => .read i (fun v => if v = 0 then .leaf true else scan is)

theorem scan_spec (is : List (Fin n)) (a : Fin n → Nat) :
    ((run (scan is) a).1 = true ↔ ∃ i ∈ is, a i = 0) ∧
    (run (scan is) a).2.length ≤ is.length := by
  induction is with
  | nil => simp [scan,run]
  | cons i is ih =>
    by_cases h : a i = 0
    · simp [scan,run,h]
    · simp [scan,run,h,ih.1,ih.2]

theorem optimal (n : Nat) :
    (run (scan (List.finRange n)) ordinary).2.length = n := by
  have spec (a : Fin n → Nat) := (scan_spec (List.finRange n) a).1
  apply Nat.le_antisymm
  · simpa only [List.length_finRange] using (scan_spec (List.finRange n) ordinary).2
  · apply lower
    intro j e
    have yes := (spec (changed j)).mpr ⟨j,List.mem_finRange j,by simp [changed]⟩
    obtain ⟨i,_,zero⟩ := (spec ordinary).mp (e.trans yes)
    simp [ordinary] at zero

end ATL.Encoding.Guarded.Probe
