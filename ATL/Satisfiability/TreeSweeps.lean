import ATL.Satisfiability.TreeTrialCost

/-! A single eager clock for the nested iterations. The initial inner
phase visits even nonclear cells. Each later phase computes one
intersection before visiting the domain. The outer loop reuses its
previous approximation for the phase and the final intersection. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work
variable {n p k : Nat} {f : InputFormula n p} {xs : Positions n p}

def reserve {X : Type} (b : Bill X) (k : Nat) : Bill X := ⟨b.out,b.probes+k⟩

theorem reserve_spec {X : Type} {b : Bill X} {x : X} {l : Nat}
    (h : Pays b x l) (k : Nat) : Pays (reserve b k) x (l+k) :=
  ⟨h.1,Nat.add_le_add_right h.2 k⟩

def first (hk : 0 < k) (r : Cache n p k) (xs : Positions n p) (c : Position n p) :=
  join ⟨c.waitSet.isEmpty,1⟩ (trial hk r xs c)

def later (hk : 0 < k) (r : Cache n p k) (xs both : Positions n p) (c : Position n p) :=
  reserve (trial hk r (if c.waitSet.isEmpty then xs else both) c) 2

def inner (hk : 0 < k) (r : Cache n p k) (xs : Positions n p) : Nat → Bill (Positions n p)
  | 0 => reserve (keep (first hk r xs) r.dom) 1
  | i+1 => reserve ((inner hk r xs i).bind fun prev =>
      (meet xs prev).bind fun both => keep (later hk r xs both) r.dom) 2

def layer (n m p h d : Nat) := loop (3^h) (trialCost n m p h d + 2)
def innerCost (n m p h d i : Nat) :=
  let v := layer n m p h d
  v + 1 + i * (meetCost n m h + v + 2)

theorem inner_spec (hk : 0 < k) (u : Pool f xs) (i : Nat) :
    Pays (inner hk (ready hk f) xs i) ((data hk f).phases xs i)
      (innerCost n f.decode.nodeCount p (signed f).length (k^n) i) := by
  have b := domain_pool hk f
  induction i with
  | zero =>
    rw [inner,Data.phases,innerCost,Nat.zero_mul,Nat.add_zero]
    apply reserve_spec
    apply keep_spec b.1
    intro c m
    have a := (show Pays (⟨c.waitSet.isEmpty,1⟩ : Bill Bool) c.waitSet.isEmpty 1 from
      ⟨rfl,Nat.le_refl _⟩).join (trial_spec hk u (b.2 c m))
    exact a.weaken (by omega)
  | succ i ih =>
    have prev := phase_pool hk f xs i
    have inter := meet_spec u prev
    have inc : Pool f (xs.filter (Data.member ((data hk f).phases xs i))) := u.filter _
    rw [inner,Data.phases]
    unfold innerCost at *
    simp only [Nat.succ_mul,← Nat.add_assoc]
    rw [Nat.add_assoc _ (meetCost ..) (layer ..)]
    apply reserve_spec
    apply ih.thenDo
    apply inter.thenDo
    apply keep_spec b.1
    intro c m
    exact reserve_spec (trial_spec hk (by split; exact u; exact inc) (b.2 c m)) 2

def outer (hk : 0 < k) (r : Cache n p k) : Nat → Bill (Positions n p)
  | 0 => ⟨r.dom,1⟩
  | i+1 => reserve ((outer hk r i).bind fun xs =>
      (inner hk r xs r.fuel).bind (meet xs)) 2

def outerCost (n m p h d i : Nat) :=
  1 + i * (innerCost n m p h d (3^h) + meetCost n m h + 2)

theorem outer_spec (hk : 0 < k) (f : InputFormula n p) (i : Nat) :
    Pays (outer hk (ready hk f) i) ((data hk f).rounds i)
      (outerCost n f.decode.nodeCount p (signed f).length (k^n) i) := by
  induction i with
  | zero =>
    rw [outerCost,Nat.zero_mul,Nat.add_zero]
    exact ⟨rfl,Nat.le_refl _⟩
  | succ i ih =>
    have u := round_pool hk f i
    rw [outer,Data.rounds,outerCost,Nat.succ_mul,← Nat.add_assoc,
      ← Nat.add_assoc _ _ 2]
    exact reserve_spec (ih.thenDo ((inner_spec hk u _).thenDo
      (meet_spec u (phase_pool hk f _ _)))) 2

def execute (hk : 0 < k) (r : Cache n p k) (start : Code n p) :=
  reserve ((outer hk r r.fuel).bind fun xs => lookup xs ⟨[start],[]⟩) 2

def executionCost (n m p h d : Nat) :=
  outerCost n m p h d (3^h) + lookupCost n m h + 2

theorem execute_spec (hk : 0 < k) (f : InputFormula n p) :
    Pays (execute hk (ready hk f) (false,f)) (data hk f).nonemptyB
      (executionCost n f.decode.nodeCount p (signed f).length (k^n)) :=
  reserve_spec ((outer_spec hk f _).thenDo
    (lookup_spec (round_pool hk f _) (start_sound f))) 2

end ATL.TreeAutomaton.Eval.Run
