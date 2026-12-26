import ATL.Complexity.ATSVerifierFamilyChoice

/-! Indexed disjunction writer. Each branch is visited once. The
per-clause tariff includes copying the outer list when flattening.
Complementary selector literals are added once per clause.
The head is a single list of positive selectors. -/
namespace ATL.Complexity.ATSVerifier.Family.Choice
open ATSClauses CNF Encoding.Guarded
variable {k m t : Nat} {s : Fin k → Nat}

theorem gate_size (h : t ≤ m) (i : Fin k) (f : Form t) :
    (gate h i f).length = f.length ∧
    occurrences (gate h i f) = f.length + occurrences f := by
  constructor
  · simp [gate]
  · induction f with
    | nil => rfl
    | cons c f ih =>
      unfold gate occurrences at *
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.length_map] at ih ⊢
      omega

theorem block_size (h : ∀ i, s i ≤ m) (f : ∀ i, Form (s i)) (c l : Nat)
    (len : ∀ i, (f i).length = c) (lit : ∀ i, occurrences (f i) = l)
    (xs : List (Fin k)) :
    let b := xs.flatMap fun i => gate (h i) i (f i)
    b.length = xs.length * c ∧ occurrences b = xs.length * (c+l) := by
  induction xs with
  | nil => simp [occurrences]
  | cons i xs ih =>
    have e (x y : Form (k+m)) : occurrences (x ++ y) = occurrences x + occurrences y := by
      simp [occurrences]
    simp only [List.flatMap_cons,List.length_append,e,ih.1,ih.2,
      (gate_size ..).1,(gate_size ..).2,len,lit,List.length_cons,Nat.succ_mul]
    exact ⟨Nat.add_comm ..,Nat.add_comm ..⟩

theorem combine_size (h : ∀ i, s i ≤ m) (f : ∀ i, Form (s i)) (c l : Nat)
    (len : ∀ i, (f i).length = c) (lit : ∀ i, occurrences (f i) = l) :
    (combine h f).length = k*c+1 ∧
    occurrences (combine h f) = k+k*(c+l) := by
  obtain ⟨u,v⟩ := block_size h f c l len lit (List.finRange k)
  simp only [List.length_finRange] at u v
  constructor
  · simp only [combine,List.length_cons,u]
  · unfold occurrences at v ⊢
    simp only [combine,List.map_cons,List.sum_cons,v,pick,List.length_map,List.length_finRange]

def branch (h : t ≤ m) (i : Fin k) (f : Bill (Form t)) : Bill (Form (k+m)) :=
  ⟨gate h i f.out,f.cost+10*f.out.length+6*occurrences f.out+5⟩

def writer (h : ∀ i, s i ≤ m) (f : ∀ i, Bill (Form (s i))) : Bill (Form (k+m)) :=
  let b := batch fun i => branch (h i) i (f i)
  ⟨pick k m :: b.out.flatten,b.cost+8*k+6⟩

theorem writer_out (h : ∀ i, s i ≤ m) (f : ∀ i, Bill (Form (s i))) :
    (writer h f).out = combine h (fun i => (f i).out) := by
  simp only [writer,batch_out,branch,combine,List.flatMap_def]

theorem writer_cost (h : ∀ i, s i ≤ m) (f : ∀ i, Bill (Form (s i))) (b : Nat)
    (cost : ∀ i, (f i).cost ≤ b)
    (len : ∀ i, (f i).out.length ≤ b)
    (lit : ∀ i, occurrences (f i).out ≤ b) :
    (writer h f).cost ≤ (17*b+17)*k+8 := by
  have t := sum_constant (fun i => (branch (h i) i (f i)).cost) (17*b+5) (by
    intro i
    have := cost i
    have := len i
    have := lit i
    simp only [branch]
    omega)
  simp only [writer,batch_cost,Nat.add_mul] at t ⊢
  omega

end ATL.Complexity.ATSVerifier.Family.Choice
