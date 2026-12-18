import ATL.Model.CofinitePower
import ATL.Model.PowerRepresentation
import ATL.Model.PlayableValidity

/-! Boundary checks. A state may be in the carrier but unreachable in
one step. The infinite example exercises localization without a game. -/
namespace ATL.Checks.Effectivity

def sink : Game (Fin 1) Bool where
  Action _ _ := Unit
  actionNonempty _ _ := ⟨()⟩
  next _ _ := false

theorem attained_only (s t : Bool) : sink.attained s t ↔ t = false := by
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨fun _ => (), rfl⟩

theorem missing (s : Bool) :
    sink.powers s (fun _ => False) (fun t => t = false) ∧
    ¬ sink.powers s (fun _ => True) (fun t => t = true) := by
  rw [sink.attained_generates s, (sink.attained_generates s).grand (sink.playable s)]
  simp [attained_only]

theorem same_powers (s : Bool) : (sink.powers s).Representable :=
  (ATL.Effectivity.finite_representable_iff (by decide : 0 < 1)
    [false, true] (by intro t; cases t <;> decide) _).mpr (sink.playable s)

def infinite : PlayableModel Unit Nat Unit where
  power _ := CofinitePower.power
  laws _ := CofinitePower.playable
  label t _ := 0 < t

theorem positive_tail (s : Nat) :
    infinite.pre (fun _ => False) (fun t => 0 < t) s :=
  ⟨False.elim, fun _ => ⟨1, fun _ h => h⟩⟩

theorem abstract_always (s : Nat) :
    infinite.sat (.always (fun _ => False) (.atom ())) s ↔ 0 < s := by
  constructor
  · rintro ⟨I, hi, inv⟩
    exact (inv s hi).1
  · intro hs
    exact ⟨fun t => 0 < t, hs, fun t ht => ⟨ht, positive_tail t⟩⟩

theorem no_local_game (s : Nat) : ¬ (infinite.power s).Representable := by
  rintro ⟨G, t, eq⟩
  exact CofinitePower.no_game G t eq

end ATL.Checks.Effectivity
