import ATL.Satisfiability.BlockPaperMap

/-! RS19, pp. 12–14. One common action set. Menus are nonempty
subsets and neither actions nor states need be finite. Strategies
are tuples of functions on nonempty state histories. -/
namespace ATL.SingleArena
open Block.Paper
variable {k : Nat} {S A B : Type}

structure Arena (k : Nat) (S A : Type) where
  act : Fin k → S → A → Prop
  live : ∀ i s, ∃ a, act i s a
  δ : (s : S) → ((i : Fin k) → {a // act i s a}) → S

namespace Arena
variable (D : Arena k S A)

include D in
theorem actions (pos : 0 < k) (s : S) : Nonempty A := by
  obtain ⟨a,_⟩ := D.live ⟨0,pos⟩ s
  exact ⟨a⟩

abbrev Choice (i : Fin k) (s : S) := {a // D.act i s a}
abbrev Joint (s : S) := (i : Fin k) → D.Choice i s
abbrev Move (C : Fin k → Prop) (s : S) := (i : Fin k) → C i → D.Choice i s
abbrev Strategy (C : Fin k → Prop) :=
  (i : Fin k) → C i → List S → (s : S) → D.Choice i s

def out {C : Fin k → Prop} (s : S) (m : D.Move C s) (t : S) : Prop :=
  ∃ j : D.Joint s, (∀ i hi, j i = m i hi) ∧ D.δ s j = t

def paths {C : Fin k → Prop} (s : S) (σ : D.Strategy C) (π : Nat → S) : Prop :=
  π 0 = s ∧ ∀ n, D.out (C:=C) (π n) (fun i hi => σ i hi (Game.past π n) (π n)) (π (n+1))

/-- The path condition enforces legality at every step. -/
theorem legal {C : Fin k → Prop} {s : S} {σ : D.Strategy C} {π : Nat → S}
    (h : D.paths s σ π) (n : Nat) : ∃ j, D.δ (π n) j = π (n+1) := by
  obtain ⟨j,_,e⟩ := h.2 n
  exact ⟨j,e⟩

def models (V : B → S → Prop) : Expr (Fin k) B → S → Prop
  | .atom a => V a
  | .bot => fun _ => False
  | .imp f g => fun s => models V f s → models V g s
  | .next C f => fun s => ∃ m : D.Move C s, ∀ t, D.out s m t → models V f t
  | .always C f => fun s => ∃ σ : D.Strategy C,
      ∀ π, D.paths s σ π → ∀ n, models V f (π n)
  | .until C f g => fun s => ∃ σ : D.Strategy C, ∀ π, D.paths s σ π →
      ∃ n, models V g (π n) ∧ ∀ j < n, models V f (π j)

def game : Game (Fin k) S where
  Action s i := D.Choice i s
  actionNonempty s i := let ⟨a,h⟩ := D.live i s; ⟨⟨a,h⟩⟩
  next := D.δ

theorem next_iff (C : Fin k → Prop) (s : S) (P : S → Prop) :
    (∃ m : D.Move C s, ∀ t, D.out s m t → P t) ↔ D.game.cpre C P s := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,fun j e => h _ ⟨j,e,rfl⟩⟩
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rintro _ ⟨j,e,rfl⟩
    exact h j e

theorem strategies (C : Fin k → Prop) (s : S) (P : (Nat → S) → Prop) :
    (∃ σ : D.Strategy C, ∀ π, D.paths s σ π → P π) ↔
      ∃ F : D.game.Strategy C, ∀ π, D.game.Outcome C s F π → P π :=
  ⟨fun ⟨σ,h⟩ => ⟨fun xs t i hi => σ i hi xs t,h⟩,
   fun ⟨F,h⟩ => ⟨fun i hi xs t => F xs t i hi,h⟩⟩

theorem truth (V : B → S → Prop) (f : Expr (Fin k) B) :
    D.models V f = holds D.game (fun s a => V a s) f := by
  induction f with
  | atom | bot => rfl
  | imp f g ih jh => rw [models,holds,ih,jh]
  | next C f ih =>
    rw [models,holds,ih]
    exact funext fun s => propext (D.next_iff C s _)
  | always C f ih =>
    rw [models,holds,ih]
    exact funext fun s => propext (D.strategies C s (fun π => ∀ n, holds D.game (fun t a => V a t) f (π n)))
  | «until» C f g ih jh =>
    rw [models,holds,ih,jh]
    exact funext fun s => propext (D.strategies C s (fun π =>
      ∃ n, holds D.game (fun t a => V a t) g (π n) ∧ ∀ j < n, holds D.game (fun t a => V a t) f (π j)))

end Arena
end ATL.SingleArena
