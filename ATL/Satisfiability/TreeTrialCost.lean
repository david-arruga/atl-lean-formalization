import ATL.Satisfiability.TreeSuccessorCost

/-! A trial visits the product of raw letter lists and relations.
The answer matches the Boolean solver using functional letters. Both
polarities and every row use the same materialized direction list. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Compare
variable {n p k : Nat} {f : InputFormula n p} {c : Position n p}
  {t : Relation n p k} {a : List (Fin p)} {ys : Positions n p}

structure Cache (n p k : Nat) where
  states : List (Code n p)
  dirs : List (Dir n k)
  acts : List (List (Fin p) × Relation n p k)
  dom : Positions n p
  fuel : Nat

/-- Extensional specification only. No construction from f inside a loop. -/
def ready (hk : 0 < k) (f : InputFormula n p) : Cache n p k :=
  ⟨signed f,List.finRange (k^n),moves f k,(data hk f).domain,3^(signed f).length⟩

def row (hk : 0 < k) (r : Cache n p k) (a : List (Fin p)) (t : Relation n p k)
    (q : Code n p) :=
  Weighted.row hk r.dirs a (requestBill r.states q t) q.1 q.2

def rowCost (n m p d : Nat) := m * Weighted.nodeCost n p d (requestPrice n m d)

theorem row_spec (hk : 0 < k) (j : (a,t) ∈ moves f k) {q : Code n p} (h : q ∈ signed f) :
    Pays (row hk (ready hk f) a t q) ((data hk f).test q (view a) t)
      (rowCost n f.decode.nodeCount p (k^n)) := by
  have b := selection_size (cross_mem.mp j).1
  rw [List.length_finRange] at b
  have u := signed_size h
  constructor
  · simp only [row,ready,Weighted.row_out hk _ _ _ _ _ rfl,request_out]
    rfl
  · exact Nat.le_trans (Weighted.row_le hk _ _ _ _ _ rfl b u
      (fun i _ hx => request_le h hx j i)) (Nat.mul_le_mul_right _ u)

def inspect (hk : 0 < k) (r : Cache n p k) (ys : Positions n p) (c : Position n p)
    (z : List (Fin p) × Relation n p k) :=
  let tests := reduce true (row hk r z.1 z.2) c.onSet
  let ok := support r.states c z.2
  let visits := reduce true (child r.states ys c z.2) r.dirs
  join (join tests ok) visits

def inspectCost (n m p h d : Nat) :=
  loop h (rowCost n m p d) + supportCost n m h d + 1 + loop d (childCost n m h d) + 1

theorem inspect_spec (hk : 0 < k) (u : Pool f ys) (b : Sound f c) (j : (a,t) ∈ moves f k) :
    Pays (inspect hk (ready hk f) ys c (a,t))
      ((data hk f).legalB c (view a) t &&
        (List.finRange (k^n)).all fun i => Data.member ys ((data hk f).sendB c t i))
      (inspectCost n f.decode.nodeCount p (signed f).length (k^n)) := by
  have r := all_spec b.1.1 (fun q h => row_spec hk j (b.1.2 q h))
  have s := all_spec (Nat.le_of_eq (List.length_finRange (n := k^n)))
    (fun i _ => child_spec hk u b j i)
  exact (r.join (support_spec b j)).join s

theorem cross_view {X Y Z : Type} (g : X → Y) (xs : List X) (ys : List Z)
    (b : Y × Z → Bool) :
    (cross (xs.map g) ys).any b = (cross xs ys).any (fun z => b (g z.1,z.2)) := by
  simp [cross,List.any_flatMap,List.any_map,Function.comp_def]

def trial (hk : 0 < k) (r : Cache n p k) (ys : Positions n p) (c : Position n p) :=
  reduce false (inspect hk r ys c) r.acts

def trialCost (n m p h d : Nat) :=
  loop (2^p * 2^(h*(d*h))) (inspectCost n m p h d)

theorem trial_spec (hk : 0 < k) (u : Pool f ys) (b : Sound f c) :
    Pays (trial hk (ready hk f) ys c) ((data hk f).preB ys c)
      (trialCost n f.decode.nodeCount p (signed f).length (k^n)) := by
  have count : (moves f k).length =
      2^p * 2^((signed f).length * (k^n * (signed f).length)) := by
    rw [moves,choice_count,letters,subsets_length,List.length_finRange]
  unfold Data.preB
  change Pays _ ((choices (signed f) ((letters p).map view) (k^n)).any _) _
  rw [choices,cross_view]
  apply any_spec (Nat.le_of_eq count)
  rintro ⟨a,t⟩ m
  exact inspect_spec hk u b m

end ATL.TreeAutomaton.Eval.Run
