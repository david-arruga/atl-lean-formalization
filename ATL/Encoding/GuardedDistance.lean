import ATL.Encoding.GuardedChain
import ATL.Encoding.GuardedPriority

/-! No target can use one location to stand for two distinct
states of the priority game. The distinguishing formulas need
only one atom and iterated empty-coalition next. -/
namespace ATL.Encoding.Guarded.Priority
variable {k d : Nat}

def world (d : Nat) (hk : 0 < k) : Model (Fin k) (Location k d) (Fin 1) := (source d hk).model

theorem countdown (hk : 0 < k) (s : Location k d) (h : s ≠ 0)
    (j : ∀ a, (world d hk).Action s a) :
    (world d hk).next s j = previous s := by
  change (row s).program.run (d:=(row s).menus) j = _
  revert j
  change ∀ j : Joint (row s).menus, (row s).program.run j = _
  rw [row,if_neg h]
  intro
  rfl

theorem chain (d : Nat) (hk : 0 < k) : Chain.Marked (world d hk) := by
  refine ⟨fun s => ?_,countdown hk⟩
  change (row s).labels[0] = true ↔ _
  by_cases e : s = 0
  · subst s; exact iff_of_true rfl rfl
  · rw [row,if_neg e]
    exact iff_of_false Bool.false_ne_true e

theorem unique {T : Type} (N : Model (Fin k) T (Fin 1)) (hk : 0 < k)
    {R : Location k d → T → Prop} (b : (world d hk).AlternatingBisimulation N R)
    {s u : Location k d} {t : T} (a : R s t) (c : R u t) : s = u :=
  Chain.unique N (chain d hk) b a c

end ATL.Encoding.Guarded.Priority
