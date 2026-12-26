import ATL.Encoding.GuardedVeto
import ATL.Encoding.GuardedSharp

/-! REP-005(2). Sharpness of the entry count, even after minimizing
over all explicit targets related by a covering alternating bisimulation.
Use one atom, binary actions at one state and forced actions elsewhere. -/
namespace ATL.Encoding.Guarded.Veto
open Compression Listed.Forward
variable {k q n : Nat}

private theorem positive (f : Fin q → Nat) (h : ∀ i, 0 < f i) (xs : List (Fin q)) :
    xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := h i
    omega

private theorem reserve (f : Fin q → Nat) (h : ∀ i, 0 < f i) (xs : List (Fin q)) (t : Fin q)
    (m : t ∈ xs) : f t + xs.length ≤ (xs.map f).sum + 1 := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with e | e
    · subst i
      have := positive f h xs
      omega
    · have := h i
      have := ih e
      omega

theorem lower (hk : 0 < k) (rs : Fin q → GameRow k 1 q)
    {R : State n → Fin q → Prop} (b : (world n hk).AlternatingBisimulation (game hk rs).toModel R)
    (rootMatch : ∃ t, R 0 t) :
    n+2 ≤ q ∧ 2^k+(n+1) ≤ sum (fun s => entries (rs s).menus) := by
  obtain ⟨t,z⟩ := rootMatch
  have cover := covered hk b z
  let f := fun s => Classical.choose (cover s)
  have rel (s) : R s (f s) := Classical.choose_spec (cover s)
  have many : n+2 ≤ q := by
    refine Priority.capacity f fun i j e => ?_
    have a := rel i
    rw [e] at a
    exact Chain.unique _ (chain _ hk) b a (rel j)
  have root : 2^k ≤ entries (rs (f 0)).menus :=
    Priority.product _ (necessary hk rs b (rel 0))
  have g := reserve (fun i => entries (rs i).menus) (fun i => entries_pos _) (List.finRange q)
    (f 0) (List.mem_finRange _)
  rw [List.length_finRange] at g
  unfold sum
  exact ⟨many,by omega⟩

theorem attained (n : Nat) (hk : 0 < k) :
    let x := source n hk
    Boundary.implicitSize x = k+2*(n+2) ∧
    (Bare.attach (normalize x).out.explicit).game.transitionCount = 2^k+(n+1) := by
  intro x
  refine ⟨size _ _,Nat.le_antisymm ?_ ?_⟩
  · have h := (tableSharp x).1
    rw [show Boundary.implicitSize x = k+2*(n+2) from size n hk,
      show x.states.val = n+2 from rfl,Nat.add_sub_cancel] at h
    exact Nat.le_trans h (Nat.le_of_eq (Nat.add_sub_assoc (Nat.succ_pos (n+1)) _))
  · rw [GameBounds.count_eq]
    let rs : State n → GameRow k 1 (n+2) := fun s => ((normalize x).out.rows s).expand
    exact (lower (n:=n) hk rs (R:=Eq) (same_states x) ⟨0,rfl⟩).2

end ATL.Encoding.Guarded.Veto
