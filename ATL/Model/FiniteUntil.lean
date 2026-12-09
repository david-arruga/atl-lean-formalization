import ATL.Game.Until
import ATL.Model.FiniteCGS

/-!
For q enumerated states the increasing until layers stabilize by layer q.
This gives a positional witness with a uniform finite deadline, and identifies
the AHK path semantics with the least fixed point (AHK 2002, §6.1).
-/
namespace ATL.Game

variable {Agent : Type} {q : Nat} (G : ATL.Game Agent (Fin q))

/-- The guarded reachability layers are stationary after at most q strict increases. -/
theorem untilLayer_stable (C : Agent → Prop) (P T : Fin q → Prop) :
    G.untilLayer C P T q = G.untilLayer C P T (q + 1) := by
  classical
  let L := G.untilLayer C P T
  have increasing (n : Nat) (s : Fin q) : L n s → L (n + 1) s := by
    induction n generalizing s with
    | zero => exact Or.inl
    | succ n ih =>
      rintro (ht | ⟨hp, hm⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨hp, G.cpre_mono C ih hm⟩
  let states (n : Nat) := (List.finRange q).filter fun s => decide (L n s)
  have mem (n : Nat) (s : Fin q) : s ∈ states n ↔ L n s := by
    simp [states, List.mem_finRange]
  have sub (n : Nat) : (states n).Sublist (states (n + 1)) := by
    have eq : (states (n + 1)).filter (fun s => decide (L n s)) = states n := by
      unfold states
      rw [List.filter_filter]
      apply List.filter_congr
      intro s _
      by_cases h : L n s
      · simp [h, increasing n s h]
      · simp [h]
    rw [← eq]
    exact List.filter_sublist
  change L q = L (q + 1)
  apply Classical.byContradiction
  intro unstable
  have persist (n d : Nat) (h : L n = L (n + 1)) : L (n + d) = L (n + d + 1) := by
    induction d with
    | zero => exact h
    | succ d ih => exact congrArg (G.untilStep C P T) ih
  have growth (n : Nat) (hn : n ≤ q) : (states n).length < (states (n + 1)).length := by
    have ne : states n ≠ states (n + 1) := by
      intro same
      have fixed : L n = L (n + 1) := funext fun s => propext (by rw [← mem, same, mem])
      exact unstable (by simpa only [Nat.add_sub_of_le hn] using persist n (q - n) fixed)
    exact Nat.lt_of_le_of_ne (sub n).length_le (fun e => ne ((sub n).length_eq.mp e))
  have lower (n : Nat) (hn : n ≤ q + 1) : n ≤ (states n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (growth n (by omega))
  have upper : (states (q + 1)).length ≤ q := by
    simpa [states] using (List.filter_sublist (p := fun s => decide (L (q + 1) s))
      (l := List.finRange q)).length_le
  have := lower (q + 1) (Nat.le_refl _)
  omega

/-- Layer q consists exactly of the states that satisfy strategic strong until. -/
theorem reachUntil_iff_layer (C : Agent → Prop) (P T : Fin q → Prop) (s : Fin q) :
    G.reachUntil C P T s ↔ G.untilLayer C P T q s := by
  constructor
  · apply G.reachUntil_induction
    intro v h
    rw [G.untilLayer_stable C P T]
    exact h
  · intro hs
    obtain ⟨move, wins⟩ := G.untilLayer_positional C P T
    refine ⟨fun _ => move, fun path hp => ?_⟩
    obtain ⟨i, _, hit⟩ := wins q s hs path hp
    exact ⟨i, hit⟩

end ATL.Game

namespace ATL.FiniteCGS

variable {k q p : Nat} (S : ATL.FiniteCGS k q p)

/-- The truth set of ⟨⟨C⟩⟩(φ U ψ) is fixed and is contained in every
pre-fixed point of Y ↦ ⟦ψ⟧ ∪ (⟦φ⟧ ∩ CPre(Y)). -/
theorem satisfies_until_least (C : Fin k → Prop) (φ ψ : ATL.Formula (Fin k) (Fin p)) :
    let M := S.toModel
    let K := M.untilStep C (M.Satisfies φ) (M.Satisfies ψ)
    let W := M.Satisfies (.until C φ ψ)
    (∀ s, W s ↔ K W s) ∧ (∀ Y, (∀ s, K Y s → Y s) → ∀ s, W s → Y s) := by
  let M := S.toModel
  let P := M.Satisfies φ
  let T := M.Satisfies ψ
  let W := M.Satisfies (.until C φ ψ)
  have eq : W = M.untilLayer C P T q :=
    funext fun s => propext (M.reachUntil_iff_layer C P T s)
  constructor
  · change ∀ s, W s ↔ M.untilStep C P T W s
    rw [eq]
    intro s
    exact iff_of_eq (congrFun (M.untilLayer_stable C P T) s)
  · intro Y closed s hw
    exact M.reachUntil_induction C P T Y closed hw

/-- One positional strategy works on the whole winning region. Every compatible
path from a winning state reaches ψ by time q and satisfies φ strictly before. -/
theorem satisfies_until_positional (C : Fin k → Prop) (φ ψ : ATL.Formula (Fin k) (Fin p)) :
    let M := S.toModel
    ∃ move : (s : Fin q) → M.CoalitionMove C s, ∀ s, M.Satisfies (.until C φ ψ) s →
      ∀ path, M.Outcome C s (fun _ => move) path →
        ∃ i ≤ q, M.Satisfies ψ (path i) ∧ ∀ j < i, M.Satisfies φ (path j) := by
  let M := S.toModel
  obtain ⟨move, wins⟩ := M.untilLayer_positional C (M.Satisfies φ) (M.Satisfies ψ)
  exact ⟨move, fun s hs => wins q s ((M.reachUntil_iff_layer C _ _ s).mp hs)⟩

end ATL.FiniteCGS
