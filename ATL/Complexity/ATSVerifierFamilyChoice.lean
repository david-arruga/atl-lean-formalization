import ATL.Complexity.ATSVerifierFamily

/-! A disjunction of CNFs with different variable counts. Reserve
one Boolean selector per branch. All branches share the same space
after those selectors. Completeness assigns that space for just one
branch, while soundness projects out any selected branch. -/
namespace ATL.Complexity.ATSVerifier.Family.Choice
open ATSClauses CNF
variable {k m t : Nat} {s : Fin k → Nat}

def selector (m : Nat) (i : Fin k) : Fin (k+m) := ⟨i.val,by omega⟩

def embed (k : Nat) (h : t ≤ m) (x : Fin t) : Fin (k+m) :=
  ⟨k+x.val,by omega⟩

def gate (h : t ≤ m) (i : Fin k) (f : Form t) : Form (k+m) :=
  f.map fun c => (selector m i,false) :: c.map fun x => (embed k h x.1,x.2)

def pick (k m : Nat) : List (Literal (k+m)) :=
  (List.finRange k).map fun i => (selector m i,true)

def combine (h : ∀ i, s i ≤ m) (f : ∀ i, Form (s i)) : Form (k+m) :=
  pick k m :: (List.finRange k).flatMap fun i => gate (h i) i (f i)

def project (k : Nat) (h : t ≤ m) (v : Fin (k+m) → Bool) : Fin t → Bool :=
  fun x => v (embed k h x)

def extend (m : Nat) (i : Fin k) (v : Fin t → Bool) : Fin (k+m) → Bool :=
  fun j => if j.val < k then decide (j.val = i.val)
    else if a : j.val-k < t then v ⟨j.val-k,a⟩ else false

theorem extended (m : Nat) (i j : Fin k) (v : Fin t → Bool) :
    extend m i v (selector m j) = decide (j = i) := by
  by_cases e : j = i
  · subst j
    simp [extend,selector,i.isLt]
  · have ne : j.val ≠ i.val := fun a => e (Fin.ext a)
    simp [extend,selector,j.isLt,e,ne]

theorem projected (h : t ≤ m) (i : Fin k) (v : Fin t → Bool) :
    project k h (extend m i v) = v := by
  funext x
  simp [project,extend,embed,x.isLt,show ¬ k + x.val < k by omega]

theorem gate_iff (h : t ≤ m) (i : Fin k) (f : Form t) (v : Fin (k+m) → Bool) :
    Holds (gate h i f) v ↔ (v (selector m i) = true → Holds f (project k h v)) := by
  constructor
  · intro yes active c hc
    obtain ⟨l,hl,e⟩ := yes _ (List.mem_map_of_mem (f := fun c =>
      (selector m i,false) :: c.map fun x => (embed k h x.1,x.2)) hc)
    rcases List.mem_cons.mp hl with rfl | rest
    · simp [active] at e
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rest
      exact ⟨x,hx,e⟩
  · intro yes c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    cases e : v (selector m i) with
    | false => exact ⟨_,List.mem_cons_self,e⟩
    | true =>
      obtain ⟨x,hx,ok⟩ := yes e b hb
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hx),ok⟩

theorem combine_iff (h : ∀ i, s i ≤ m) (f : ∀ i, Form (s i)) (v : Fin (k+m) → Bool) :
    Holds (combine h f) v ↔
      (∃ i : Fin k, v (selector m i) = true) ∧
      ∀ i : Fin k, v (selector m i) = true → Holds (f i) (project k (h i) v) := by
  constructor
  · intro yes
    constructor
    · obtain ⟨x,hx,e⟩ := yes _ List.mem_cons_self
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨i,e⟩
    · intro i
      exact (gate_iff ..).mp (fun c hc => yes c (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hc⟩)))
  · rintro ⟨⟨i,e⟩,ok⟩ c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),e⟩
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp rest
      exact (gate_iff ..).mpr (ok j) c hj

theorem correct (h : ∀ i, s i ≤ m) (f : ∀ i, Form (s i)) :
    Sat (combine h f) ↔ ∃ i : Fin k, Sat (f i) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨⟨i,e⟩,ok⟩ := (combine_iff h f v).mp hv
    exact ⟨i,_,ok i e⟩
  · rintro ⟨i,v,hv⟩
    refine ⟨extend m i v,(combine_iff ..).mpr ⟨⟨i,by simp [extended]⟩,?_⟩⟩
    intro j e
    rw [extended,decide_eq_true_eq] at e
    subst j
    rw [projected]
    exact hv

end ATL.Complexity.ATSVerifier.Family.Choice
