import ATL.Encoding.RelationEvents

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


/-- Reject large signatures after parsing but before building any
profiles. Only the player count is capped. -/
def limited (K : Nat) (w : Word) (back : Bool) : Option Bool × Nat :=
  let read := pair.run w
  match read.1 with
  | some (z,[]) =>
    if z.left.players.val ≤ K then
      let ans := run z back
      (ans.1,read.2+ans.2)
    else (none,read.2)
  | _ => (none,read.2)

theorem limited_eq (K : Nat) (w : Word) (back : Bool)
    (h : ∀ z, decode w = some z → z.left.players.val ≤ K) :
    limited K w back = meter w back := by
  unfold limited meter
  dsimp only
  cases e : (pair.run w).1 with
  | none => rfl
  | some a =>
    obtain ⟨z,r⟩ := a
    cases r with
    | nil => simp [h z (by simp [decode,e])]
    | cons => rfl

theorem over (K : Nat) (w : Word) (back : Bool) (z : Instance)
    (e : decode w = some z) (h : ¬z.left.players.val ≤ K) :
    limited K w back = (none,(pair.run w).2) := by
  have g : (pair.run w).1 = some (z,[]) :=
    (pair.exactRead ..).mpr (by simpa using (decoded _ _).mp e)
  simp [limited,g,h]

theorem all_words (K : Nat) (w : Word) (back : Bool) :
    (limited K w back).2 ≤ budget K w.length := by
  by_cases h : ∀ z, decode w = some z → z.left.players.val ≤ K
  · rw [limited_eq _ _ _ h]
    exact fixed_word _ _ _ h
  · simp only [Classical.not_forall] at h
    obtain ⟨z,e,h⟩ := h
    rw [over K w back z e h]
    exact Nat.le_trans (attempts w) (Nat.le_add_right ..)

theorem limited_iff (K : Nat) (w : Word) (back b : Bool) :
    (limited K w back).1 = some b ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
        ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  by_cases h : ∀ z, decode w = some z → z.left.players.val ≤ K
  · rw [limited_eq _ _ _ h,erase_meter,verdict]
    exact ⟨fun ⟨z,e,o⟩ => ⟨z,e,h z ((decoded ..).mpr e),o⟩,
      fun ⟨z,e,_,o⟩ => ⟨z,e,o⟩⟩
  · simp only [Classical.not_forall] at h
    obtain ⟨z,e,h⟩ := h
    rw [over K w back z e h]
    simp [← decoded,e,h]

end ATL.Encoding.Listed.Relation
