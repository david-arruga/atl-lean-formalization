import ATL.Complexity.ATSVerifierRules

/-! Any model of the tableau must contain the entire actual computation
on the selected witness, even if the model asserts additional facts.
For completeness, marking exactly the actual computation suffices. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding ATSClauses.CNF

variable {n a H p : Nat} (M : Machine n a)

theorem forced (u : Word) (v : Assignment n a H p) (a₀ : Initial M u v) (s : Closed M v)
    (t : Nat) (h : t ≤ H) (i : Index H) :
    Mark v ⟨t,Nat.lt_succ_of_le h⟩ i (M.circularRun H (u ++ unpack p (read v)) t i) := by
  induction t generalizing i with
  | zero =>
    rw [← seed_eq]
    exact a₀ i
  | succ t ih =>
    rw [Machine.circularRun]
    exact s ⟨t,h⟩ i _ _ _ (ih (Nat.le_of_succ_le h) _) (ih (Nat.le_of_succ_le h) _)
      (ih (Nat.le_of_succ_le h) _)

theorem sound (u : Word) (v : Assignment n a H p) (h : u.length + p ≤ H)
    (e : Holds (tableau M H p u) v) :
    M.observe (u ++ unpack p (read v)) H = some true := by
  obtain ⟨a₀,s,f⟩ := (holds_iff M u v).mp e
  apply (good_iff M _ (H:=H) (by rwa [List.length_append,unpack_length])).mp
  exact fun i => f i _ (forced M u v a₀ s H (Nat.le_refl H) i)

/-- The chosen tape and its actual rows give the canonical assignment. -/
def actual (H : Nat) (u : Word) (g : Fin (p+1) → Bool) : Assignment n a H p :=
  fun j => match (codes n a H p).decode j with
    | .inl k => g k
    | .inr (t,i,x) => decide (M.circularRun H (u ++ unpack p g) t.val i = x)

theorem read_actual (H : Nat) (u : Word) (g : Fin (p+1) → Bool) :
    read (actual M H u g) = g := by
  funext k
  simp [read,actual,witness]

theorem mark_actual (u : Word) (g : Fin (p+1) → Bool)
    (t : Fin (H+1)) (i : Index H) (x : Cell n a) :
    Mark (actual M H u g) t i x ↔ M.circularRun H (u ++ unpack p g) t.val i = x := by
  simp [Mark,actual,fact]

theorem complete (u : Word) (g : Fin (p+1) → Bool) (h : u.length + p ≤ H)
    (e : M.observe (u ++ unpack p g) H = some true) :
    Holds (tableau M H p u) (actual M H u g) := by
  apply (holds_iff M u _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [mark_actual,read_actual,seed_eq]
    rfl
  · intro t i l c r hl hc hr
    rw [mark_actual] at hl hc hr ⊢
    rw [← hl,← hc,← hr]
    rfl
  · intro i x hx
    rw [mark_actual] at hx
    rw [← hx]
    exact (good_iff M _ (H:=H) (by rwa [List.length_append,unpack_length])).mpr e i

theorem tableau_iff (u : Word) (h : u.length + p ≤ H) :
    Sat (tableau M H p u) ↔
      ∃ z : Word, z.length = p ∧ M.observe (u ++ z) H = some true := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,unpack_length _,sound M u v h hv⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨_,complete M u (fill p z) h (by rwa [unpack_fill z hz])⟩

theorem correct (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    Sat (formula M H p w) ↔
      ∃ z : Word, z.length = p ∧ M.observe (putHeader w.length (w ++ z)) H = some true := by
  rw [formula,tableau_iff M _ (by rwa [prefix_length])]
  simp only [prefix_pair]

end ATL.Complexity.ATSVerifier
