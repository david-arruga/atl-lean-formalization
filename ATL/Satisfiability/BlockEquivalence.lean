import ATL.Satisfiability.BlockExpand

/-! Equisatisfiability on finite games for arbitrary original ATL,
including intermediate coalitions and strategic nesting. -/
namespace ATL.Block
variable {A S : Type} {p : Nat} (M : Model A S (Fin p))

theorem march (C : A → Prop) (Y : S × Phase p → Prop) (s : S)
    (i : Phase p) (d : Nat) (h : i.val+d < width p) :
    power (expand M).toGame C Y d (s,i) ↔ Y (s,⟨i.val+d,h⟩) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [power,interior M s i (by omega),ih _ (by simp; omega)]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem round (C : A → Prop) (Y : S × Phase p → Prop) (s : S)
    (i : Phase p) (d : Nat) (h : i.val+d+1 = width p) :
    power (expand M).toGame C Y (d+1) (s,i) ↔ M.cpre C (fun t => Y (t,zero p)) s := by
  induction d generalizing i with
  | zero => exact last M s i h C Y
  | succ d ih =>
    rw [power,interior M s i (by omega)]
    exact ih _ (by simp; omega)

def embed (p : Nat) (s : S) (t : S × Phase p) := t = (s,zero p)

theorem sampling : Sample M.toGame (expand M).toGame
    ((expand M).Satisfies mark) (2*p+2) (embed p) where
  hit := by rintro s _ rfl; exact (marked M _ _).mpr rfl
  gap := by rintro s _ rfl; exact (boundaries _ (framed M s)).1
  forth := by
    rintro C P Q f s _ rfl h
    exact (round M C Q s (zero p) _ (by simp [zero,width])).mpr
      (M.cpre_mono C (fun u => f u _ rfl) h)
  back := by
    rintro C P Q f _ s rfl h
    exact M.cpre_mono C (fun u => f _ u rfl) ((round M C P s (zero p) _ (by simp [zero,width])).mp h)

theorem painted (i : Fin p) (s : S) :
    (expand M).Satisfies (xs empty bit (slot i)) (s,zero p) ↔ M.label s i := by
  rw [xs_eq,march M _ _ _ _ _ (by simp [zero,slot,width])]
  change paint M s (0+slot i) ↔ _
  constructor
  · rintro (a|a|⟨j,e,h⟩)
    · unfold slot at a; omega
    · unfold slot at a; omega
    · have eq : i = j := Fin.ext (by unfold slot at e; omega)
      exact eq.symm ▸ h
  · exact fun h => .inr (.inr ⟨i,Nat.zero_add _,h⟩)

theorem encode (f : Formula A (Fin p)) {s : S} (h : M.Satisfies f s) :
    (expand M).Satisfies (translate f) (s,zero p) := by
  refine ((expand M).satisfies_conj ..).mpr ⟨framed M s,?_⟩
  apply (truth M (expand M) (sampling M) _ f s _ rfl).mp h
  rintro i t _ rfl
  exact (painted M i t).symm

theorem equivalent {k : Nat} (f : Formula (Fin k) (Fin p)) :
    FiniteSatisfiable (translate f) ↔ FiniteSatisfiable f := by
  refine ⟨inverse f,?_⟩
  rintro ⟨q,M,s,h⟩
  exact finiteSatisfiable_of_satisfies M.players_pos 0 _ (encode M.toModel f h)

end ATL.Block
