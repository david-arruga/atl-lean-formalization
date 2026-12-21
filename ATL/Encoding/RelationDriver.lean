import ATL.Encoding.RelationUnpackBound

/-! Composition lemmas for the physical controllers. Each link must
exhibit a concrete transition on the live prefix and a fixed wiring
at its terminal configuration. -/
namespace ATL.Encoding.Listed.Relation.VM
open Forward

structure Driver (α : Type) where
  tick : α → α
  stopped : α → Bool

namespace Driver
variable {α β : Type} (P : Driver α)

def run : Nat → α → α
  | 0,x => x
  | n+1,x => run n (P.tick x)

theorem add (m n : Nat) (x : α) : P.run (m+n) x = P.run n (P.run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

structure First (x : α) (t : Nat) (y : α) : Prop where
  eq : P.run t x = y
  stop : P.stopped y
  live : ∀ i, i < t → P.stopped (P.run i x) = false

theorem immediate (x : α) (h : P.stopped x) : P.First x 0 x :=
  ⟨rfl,h,fun i g => by omega⟩

variable {P} {x y : α} {t : Nat}

theorem First.lift (a : P.First x t y) (Q : Driver β) (f : α → β)
    (link : ∀ u, P.stopped u = false → Q.tick (f u) = f (P.tick u)) (i : Nat) (h : i ≤ t) :
    Q.run i (f x) = f (P.run i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add _ i 1,add P i 1,ih (by omega)]
    exact link _ (a.live i h)

theorem First.thenRun (a : P.First x t y) (Q : Driver β) (f : α → β)
    (link : ∀ u, P.stopped u = false → Q.tick (f u) = f (P.tick u))
    (active : ∀ u, Q.stopped (f u) = false) {n : Nat} {z : β}
    (b : Q.First (Q.tick (f y)) n z) : Q.First (f x) (t+1+n) z := by
  have g : Q.run (t+1) (f x) = Q.tick (f y) := by
    rw [add _ t 1,a.lift Q f link _ (by omega),a.eq]
    rfl
  refine ⟨by rw [add _ (t+1),g,b.eq],b.stop,?_⟩
  intro i h
  by_cases u : i ≤ t
  · rw [a.lift Q f link _ u,active]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
  rw [add _ (t+1),g]
  exact b.live _ (by omega)

def localTape {σ : Type} (p : Local.Program σ) : Driver (Local.System σ) :=
  ⟨Local.pulse p,fun s => Local.stopped p s.phase⟩

theorem localRun {σ : Type} (p : Local.Program σ) (n : Nat) (x : Local.System σ) :
    (localTape p).run n x = Local.after p n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

theorem localFirst {σ : Type} (p : Local.Program σ) {x y : Local.System σ}
    (g : Local.after p t x = y ∧
      ∀ j, Local.stopped p (Local.after p j x).phase = true ↔ t ≤ j) :
    (localTape p).First x t y := by
  refine ⟨by rw [localRun,g.1],?_,?_⟩
  · rw [← g.1]; exact (g.2 t).mpr (Nat.le_refl _)
  · intro j lt
    rw [localRun]
    exact Bool.eq_false_iff.mpr (fun h => Nat.not_le_of_lt lt ((g.2 j).mp h))

end Driver
end ATL.Encoding.Listed.Relation.VM
