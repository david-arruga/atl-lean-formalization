import ATL.Complexity.Local
import ATL.Complexity.Decision

/-! Backward cell claims for a synchronous update. The index type can
describe the integer tape or a finite cycle. -/

namespace ATL.Complexity
variable {n a : Nat} {ι : Type}

/-- The two neighbours and the initial row are the only geometry needed
to unfold a claim. Every recursive premise decreases time by one. -/
structure Layout (ι : Type) (n a : Nat) where
  left : ι → ι
  right : ι → ι
  seed : ι → Cell n a

namespace Layout
variable (G : Layout ι n a) (M : Machine n a)

def Claim : Nat → ι → Cell n a → Prop
  | 0, i, x => G.seed i = x
  | t+1, i, x => ∃ l m r, M.localRule l m r = x ∧
      Claim t (G.left i) l ∧ Claim t i m ∧ Claim t (G.right i) r

/-- Agreement with any forward computation that obeys the local equation. -/
theorem claim_iff (rows : Nat → ι → Cell n a) (zero : rows 0 = G.seed)
    (step : ∀ t i, rows (t+1) i =
      M.localRule (rows t (G.left i)) (rows t i) (rows t (G.right i)))
    (t : Nat) (i : ι) (x : Cell n a) :
    G.Claim M t i x ↔ rows t i = x := by
  induction t generalizing i x with
  | zero => rw [Claim, zero]
  | succ t ih =>
    rw [Claim, step]
    constructor
    · rintro ⟨l,m,r,e,hl,hm,hr⟩
      rw [(ih _ _).mp hl, (ih _ _).mp hm, (ih _ _).mp hr, e]
    · intro e
      exact ⟨_,_,_,e,(ih _ _).mpr rfl,(ih _ _).mpr rfl,(ih _ _).mpr rfl⟩

/-- A report requires a marked cell whose control actually halts. -/
def Reports (t : Nat) (b : Bool) : Prop :=
  ∃ i s q, G.Claim M t i ⟨s,some q⟩ ∧ M.answer q = some b

end Layout

namespace Machine
variable (M : Machine n a)

def line (w : List Bool) : Layout Int n a :=
  ⟨fun i => i-1, fun i => i+1, (M.initial w).row⟩

theorem line_claim_iff (w : List Bool) (t : Nat) (i : Int) (x : Cell n a) :
    (M.line w).Claim M t i x ↔ (M.run w t).row i = x := by
  rw [← M.evolution_eq]
  exact (M.line w).claim_iff M (M.evolution w) rfl (fun _ _ => rfl) t i x

theorem line_claim_unique (w : List Bool) (t : Nat) (i : Int) :
    ∃ x, (M.line w).Claim M t i x ∧ ∀ y, (M.line w).Claim M t i y → y = x := by
  simp only [line_claim_iff]
  exact ⟨_,rfl,fun _ e => e.symm⟩

theorem marked_claim_iff (w : List Bool) (t : Nat) (i : Int) (s : Symbol a) (q : Fin n) :
    (M.line w).Claim M t i ⟨s,some q⟩ ↔
      (M.run w t).tape i = s ∧ i = (M.run w t).head ∧ q = (M.run w t).control := by
  rw [line_claim_iff]
  by_cases e : i = (M.run w t).head <;> simp [Config.row, e, eq_comm]

theorem line_reports_iff (w : List Bool) (t : Nat) (b : Bool) :
    (M.line w).Reports M t b ↔ M.observe w t = some b := by
  constructor
  · rintro ⟨i,s,q,h,a⟩
    rw [(M.marked_claim_iff ..).mp h |>.2.2] at a
    exact a
  · intro h
    exact ⟨(M.run w t).head,_,_,(M.marked_claim_iff ..).mpr ⟨rfl,rfl,rfl⟩,h⟩

theorem line_reports_firstHalt (w : List Bool) (t : Nat) (b : Bool) :
    (M.line w).Reports M t b ↔ ∃ s ≤ t, M.FirstHalt w s b := by
  rw [line_reports_iff, observe_iff]

theorem DecidesWithin.local_accepts {M : Machine n a} {L : Language} {T : Nat → Nat}
    (h : M.DecidesWithin L T) (w : List Bool) {t : Nat} (le : T w.length ≤ t) :
    (M.line w).Reports M t true ↔ L w := by
  rw [line_reports_iff, h.accepts w le]

theorem DecidesWithin.local_rejects {M : Machine n a} {L : Language} {T : Nat → Nat}
    (h : M.DecidesWithin L T) (w : List Bool) {t : Nat} (le : T w.length ≤ t) :
    (M.line w).Reports M t false ↔ ¬ L w := by
  rw [line_reports_iff, h.rejects w le]

end Machine
end ATL.Complexity
