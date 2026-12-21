import ATL.Model.FiniteLayers

/-! A descending test on a rectangle of states. A covering list of
pairs suffices, even if it contains duplicates. -/
namespace ATL.PairRefinement
variable {S T : Type}

def pairs (xs : List S) (ys : List T) := xs.flatMap fun s => ys.map (s, ·)

theorem mem (xs : List S) (ys : List T) (s : S) (t : T) :
    (s,t) ∈ pairs xs ys ↔ s ∈ xs ∧ t ∈ ys := by simp [pairs]

theorem length (xs : List S) (ys : List T) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons s xs ih =>
    rw [show pairs (s::xs) ys = ys.map (s, ·) ++ pairs xs ys from rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem stable (zs : List (S × T)) (covers : ∀ s t, (s,t) ∈ zs)
    (R : Nat → S → T → Prop)
    (down : ∀ n s t, R (n+1) s t → R n s t)
    (advance : ∀ n, R n = R (n+1) → R (n+1) = R (n+2)) :
    R zs.length = R (zs.length+1) := by
  let L (n : Nat) (i : Fin zs.length) := ¬ R n (zs.get i).1 (zs.get i).2
  have reflect (n) (e : L n = L (n+1)) : R n = R (n+1) := by
    funext s t
    obtain ⟨i,h⟩ := List.mem_iff_get.mp (covers s t)
    have g := congrFun e i
    simp only [L,h] at g
    exact propext ⟨fun a => Classical.byContradiction fun b => (g.mpr b) a,down n s t⟩
  apply reflect
  apply finiteLayer_stable L (fun n i h x => h (down n _ _ x))
  intro n e
  exact congrArg (fun r i => ¬ r (zs.get i).1 (zs.get i).2) (advance n (reflect n e))

theorem rectangle (xs : List S) (ys : List T) (cx : ∀ x, x ∈ xs) (cy : ∀ y, y ∈ ys)
    (R : Nat → S → T → Prop)
    (down : ∀ n s t, R (n+1) s t → R n s t)
    (advance : ∀ n, R n = R (n+1) → R (n+1) = R (n+2)) :
    R (xs.length*ys.length) = R (xs.length*ys.length+1) := by
  rw [← length]
  exact stable _ (fun s t => (mem ..).mpr ⟨cx s,cy t⟩) _ down advance

end ATL.PairRefinement
