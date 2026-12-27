import ATL.Complexity.SingleReading

/-! A common action set with an infinite menu at one state.
The empty coalition wins strong until, but has no common deadline.
The finite-menu transfer changes the witness. -/
namespace ATL.SingleArena.Diagnostic
open Block.Paper
abbrev S := Option Nat
def D : Arena 1 S Nat where
  act _ s a := s = none ∨ a = 0
  live _ _ := ⟨0,.inr rfl⟩
  δ
    | none, j => some (j 0).val
    | some n, _ => some n.pred

def V (_ : Fin 1) (s : S) := s = some 0
def C : Fin 1 → Prop := fun _ => False
def goal : Expr (Fin 1) (Fin 1) := .until C (.imp .bot .bot) (.atom 0)

def path (n : Nat) : Nat → S
  | 0 => none
  | i+1 => some (n-i)

theorem delay (σ : D.Strategy C) (n : Nat) : D.paths none σ (path n) := by
  refine ⟨rfl,?_⟩
  intro i
  cases i with
  | zero => exact ⟨fun _ => ⟨n,.inl rfl⟩,fun _ h => h.elim,rfl⟩
  | succ i =>
    refine ⟨fun _ => ⟨0,.inr rfl⟩,fun _ h => h.elim,?_⟩
    change some (n-i).pred = some (n-(i+1))
    congr 1

theorem unbounded (σ : D.Strategy C) (n : Nat) :
    ∃ π, D.paths none σ π ∧ ∀ j ≤ n, ¬ V 0 (π j) := by
  refine ⟨_,delay σ n,?_⟩
  rintro (_|j) hj
  · exact nofun
  · simp [path,V]; omega

theorem won : D.models V goal none := by
  refine ⟨fun _ h => h.elim,fun π h => ?_⟩
  have step (i t : Nat) (e : π i = some t) : π (i+1) = some t.pred := by
    obtain ⟨j,_,a⟩ := h.2 i
    exact a.symm.trans (by generalize π i = s at *; subst s; rfl)
  obtain ⟨n,b⟩ : ∃ n, π 1 = some n := by
    obtain ⟨j,_,e⟩ := h.2 0
    rw [← e]
    generalize u : π 0 = s at j ⊢
    rw [h.1] at u
    subst s
    exact ⟨(j 0).val,rfl⟩
  have hit (i : Nat) : π (i+1) = some (n-i) := by
    induction i with
    | zero => exact b
    | succ i ih =>
      rw [step _ _ ih]
      congr 1
  exact ⟨n+1,by simpa [Arena.models,V] using hit n,fun _ _ h => h⟩

example : Sat (by decide : 0 < 1) goal :=
  (finiteMenus (by decide : 0 < 1) goal).mp ⟨S,Nat,D,V,none,won⟩

end ATL.SingleArena.Diagnostic
