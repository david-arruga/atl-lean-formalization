import ATL.Satisfiability.TreeLookups

/-! Relation support, inter-phase intersections, outer filters and
the final membership test. Count equality probes separately from the
signed transition and direction clocks. -/
namespace ATL.AlternatingTree.Data
open Bill
variable {L Q : Type} {d : Nat} [DecidableEq Q] (D : Data L Q d)

def supportBill (c : Cell Q) (t : Table Q d) : Bill Bool :=
  let v := scan (fun z : Q × Fin d × Q =>
    both (findAll c.onSet z.1) (findAll D.states z.2.2)) t
  ⟨v.out.all id,v.probes⟩

theorem support_spec {c : Cell Q} (m : c ∈ D.domain) {t : Table Q d} {a : L}
    (j : (a,t) ∈ choices D.states D.alphabet d) :
    (D.supportBill c t).out =
      t.all (fun z => c.onSet.contains z.1 && D.states.contains z.2.2) ∧
    (D.supportBill c t).probes ≤
      D.states.length * (d * D.states.length) * (2 * D.states.length) := by
  constructor
  · simp only [supportBill,scan_out,List.all_map,Function.comp_def,id,both,find_out]
  · have u := (D.domain_bound.2 _ m).1
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (relation_size j))
    unfold supportBill
    dsimp only
    apply scan_le
    intro x _
    simp only [both,find_count]
    omega

def intersect (xs ys : List (Cell Q)) := collect xs (lookup ys)

def matchCost (h : Nat) := 3 ^ h * (4 * (h*h))
def joinCost (h : Nat) := 3 ^ h * matchCost h

theorem intersect_spec {xs ys : List (Cell Q)} (u : D.bounded xs) (v : D.bounded ys) :
    (intersect xs ys).out = xs.filter (member ys) ∧
    (intersect xs ys).probes ≤ joinCost D.states.length := by
  constructor
  · simp only [intersect,collect_out,lookup_out]
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ u.1)
    exact collect_le xs (lookup ys) _ (fun c m =>
      D.lookup_le v c (u.2 c m).1 (u.2 c m).2.1)

def joins (xs : List (Cell Q)) : Nat → Bill (List (Cell Q))
  | 0 => ⟨D.phases xs 0,0⟩
  | k+1 => (joins xs k).bind fun prev =>
    let z := intersect xs prev
    ⟨D.domain.filter (fun c => D.preB (if c.waitSet.isEmpty then xs else z.out) c),z.probes⟩

theorem joins_spec {xs : List (Cell Q)} (u : D.bounded xs) (k : Nat) :
    (D.joins xs k).out = D.phases xs k ∧
    (D.joins xs k).probes ≤ k * joinCost D.states.length := by
  induction k with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    have b := D.intersect_spec u (D.phases_bound xs k)
    simp only [joins,Bill.bind,ih.1,b.1,Nat.succ_mul]
    exact ⟨rfl,Nat.add_le_add ih.2 b.2⟩

def updates : Nat → Bill (List (Cell Q))
  | 0 => ⟨D.domain,0⟩
  | k+1 => (updates k).bind fun xs =>
      (D.joins xs (3 ^ D.states.length)).bind (intersect xs)

theorem updates_spec (k : Nat) :
    (D.updates k).out = D.rounds k ∧ (D.updates k).probes ≤
      k * ((3 ^ D.states.length + 1) * joinCost D.states.length) := by
  induction k with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    have u := D.rounds_bound k
    have j := D.joins_spec u (3 ^ D.states.length)
    have b := D.intersect_spec u (D.phases_bound (D.rounds k) (3 ^ D.states.length))
    simp only [updates,Bill.bind,ih.1,j.1,b.1]
    constructor
    · rfl
    · rw [Nat.succ_mul]
      apply Nat.add_le_add ih.2
      rw [Nat.succ_mul]
      exact Nat.add_le_add j.2 b.2

def administrative :=
  (D.updates (3 ^ D.states.length)).bind fun xs => lookup xs ⟨[D.start],[]⟩

def extraCost (h : Nat) := 3 ^ h * ((3 ^ h + 1) * joinCost h) + matchCost h

theorem administrative_spec {M : Machine L Q d} (r : D.Represents M) :
    D.administrative.out = D.nonemptyB ∧
    D.administrative.probes ≤ extraCost D.states.length := by
  have pos : 0 < D.states.length := by rw [r.states]; exact List.length_pos_of_mem M.initial
  have v := D.updates_spec (3 ^ D.states.length)
  simp only [administrative,Bill.bind,v.1,lookup_out,nonemptyB,true_and]
  exact Nat.add_le_add v.2 (D.lookup_le (D.rounds_bound _) _ pos (Nat.zero_le _))

end ATL.AlternatingTree.Data
