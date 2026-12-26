import ATL.Satisfiability.HintikkaRanks

/-! Round-robin copies of live states. Keep the current slot while a
profile advances its pending request. All other profiles change slots.
The same deterministic successor function serves all eventualities. -/
namespace ATL.Hintikka.Tableau.Board

def rotate {k : Nat} (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val < k then ⟨i.val + 1,by omega⟩ else 0

def distance {k : Nat} (j i : Fin (k+1)) : Nat :=
  if i.val ≤ j.val then j.val - i.val else k + 1 - i.val + j.val

theorem nearer {k : Nat} {i j : Fin (k+1)} (ne : i ≠ j) :
    distance j (rotate i) < distance j i := by
  have b : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold rotate distance
  split <;> simp only [Fin.val_zero] <;> grind

variable {n k : Nat} {P S : Type} {B : Board n P S}

structure Cycle (B : Board n P S) (k : Nat) extends B.Ranks where
  task : Fin (k+1) → F n P
  cover : ∀ s f, B.label s f → ∃ j, task j = f

namespace Cycle
variable (R : Cycle B k)
abbrev State (S : Type) (k : Nat) := S × Fin (k+1)
def active (z : State S k) (v : B.V z.1) :=
  pending (B.label z.1) (R.task z.2) ∧ B.follows z.1 v (R.task z.2)

theorem select (z : State S k) (v : B.V z.1) :
    ∃ t, B.edge z.1 v t ∧ (R.active z v → R.rank t (R.task z.2) < R.rank z.1 (R.task z.2)) := by
  by_cases a : R.active z v
  · obtain ⟨t,e,b⟩ := R.lower _ _ _ a.1 a.2
    exact ⟨t,e,fun _ => b⟩
  · obtain ⟨t,e⟩ := B.total z.1 v
    exact ⟨t,e,fun h => (a h).elim⟩

noncomputable def child (z : State S k) (v : B.V z.1) : State S k := by
  classical
  exact ⟨(R.select z v).choose,if R.active z v then z.2 else rotate z.2⟩

theorem edge (z : State S k) (v : B.V z.1) : B.edge z.1 v (R.child z v).1 :=
  (R.select z v).choose_spec.1

def cost (z : State S k) := R.rank z.1 (R.task z.2)

theorem decrease (j : Fin (k+1)) (z : State S k) (v : B.V z.1)
    (a : pending (B.label z.1) (R.task j)) (b : B.follows z.1 v (R.task j)) :
    distance j (R.child z v).2 < distance j z.2 ∨
    ((R.child z v).2 = z.2 ∧ R.cost (R.child z v) < R.cost z) := by
  classical
  by_cases h : R.active z v
  · have eq : (R.child z v).2 = z.2 := by simp [child,h]
    refine .inr ⟨eq,?_⟩
    unfold cost
    rw [eq]
    exact (R.select z v).choose_spec.2 h
  · have ne : z.2 ≠ j := by
      intro e
      subst j
      exact h ⟨a,b⟩
    exact .inl (by simpa [child,h] using nearer ne)

theorem service (f : F n P) (Y : State S k → Prop)
    (hit : ∀ z, B.label z.1 f → ¬ pending (B.label z.1) f → Y z)
    (step : ∀ z, pending (B.label z.1) f →
      (∀ v, B.follows z.1 v f → Y (R.child z v)) → Y z)
    (z : State S k) (d : B.label z.1 f)
    (carry : ∀ (z : State S k) (v : B.V z.1), pending (B.label z.1) f →
      B.follows z.1 v f → B.label (R.child z v).1 f) : Y z := by
  obtain ⟨j,e⟩ := R.cover z.1 f d
  subst f
  induction q : distance j z.2 using Nat.strongRecOn generalizing z with
  | ind t outer =>
    induction u : R.cost z using Nat.strongRecOn generalizing z with
    | ind c inner =>
      by_cases a : pending (B.label z.1) (R.task j)
      · refine step z a (fun v b => ?_)
        have l := carry z v a b
        rcases R.decrease j z v a b with h | ⟨eq,h⟩
        · exact outer _ (q ▸ h) _ l rfl
        · exact inner _ (u ▸ h) _ l (by rw [eq,q]) rfl
      · exact hit z d a

noncomputable def game : Game (Fin n) (State S k) where
  Action z _ := Fin (B.order z.1).width
  actionNonempty z _ := ⟨⟨0,B.positive z.1⟩⟩
  next := R.child

theorem image : R.game.ImageFinite := fun z =>
  ⟨(B.profiles z.1).map (R.child z),fun v => List.mem_map.mpr ⟨v,B.complete _ v,rfl⟩⟩

end Cycle
end ATL.Hintikka.Tableau.Board
