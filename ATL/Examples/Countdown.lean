import ATL.Model.BisimulationDepth

/-! A family with arbitrarily large minimum distinguishing X-depth.
One finite deterministic game counts down to a visible goal; the other
loops forever with that atom false. -/
namespace ATL.Examples.Countdown

private def pred {k : Nat} (s : Fin (k+1)) : Fin (k+1) :=
  ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) s.isLt⟩

def counter (k : Nat) : Model Unit (Fin (k+1)) Unit where
  Action _ _ := Unit
  actionNonempty _ _ := ⟨()⟩
  next s _ := pred s
  label s _ := s.val = 0

def dark : Model Unit (Fin 1) Unit where
  Action _ _ := Unit
  actionNonempty _ _ := ⟨()⟩
  next _ _ := 0
  label _ _ := False

/-- At time zero values are observed, so the first failed round equals
the distance to the goal. The statement includes the goal itself. -/
theorem round_iff {k : Nat} (d : Nat) (s : Fin (k+1)) :
    (counter k).bisimRound dark d s 0 ↔ d < s.val := by
  induction d generalizing s with
  | zero =>
    change (∀ _ : Unit, s.val = 0 ↔ False) ↔ 0 < s.val
    simp [Nat.pos_iff_ne_zero]
  | succ d ih =>
    constructor
    · intro h
      obtain ⟨move, replies⟩ := h.2.1 (fun _ => True) (fun _ _ => ())
      obtain ⟨_, ⟨_, _, rfl⟩, hr⟩ := replies 0 ⟨fun a => move a trivial, fun _ _ => rfl, rfl⟩
      have bound := (ih (pred s)).mp hr
      change d < s.val - 1 at bound
      omega
    · intro depth
      have same := (ih (pred s)).mpr (by change d < s.val - 1; omega)
      refine ⟨fun _ => ⟨fun hit => ?_, False.elim⟩, ?_, ?_⟩
      · change s.val = 0 at hit; omega
      · intro C m
        refine ⟨fun _ _ => (), ?_⟩
        rintro _ ⟨_, _, rfl⟩
        exact ⟨pred s, ⟨fun _ => (), fun a ha => @Subsingleton.elim Unit _ () (m a ha), rfl⟩, same⟩
      · intro C m
        refine ⟨fun _ _ => (), ?_⟩
        rintro _ ⟨_, _, rfl⟩
        exact ⟨0, ⟨fun _ => (), fun a ha => @Subsingleton.elim Unit _ () (m a ha), rfl⟩, same⟩

theorem agree_up_to_iff (k d : Nat) :
    (counter k).AgreeOn dark (Model.nextAtDepth d).mem (Fin.last k) 0 ↔ d < k :=
  ((counter k).bisimRound_iff_agreeOn dark (Game.imageFinite_fin _) (Game.imageFinite_fin _) ..).symm.trans
    (round_iff d (Fin.last k))

end ATL.Examples.Countdown
