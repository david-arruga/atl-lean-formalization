import ATL.Model.FiniteCGS

/-! Executable one-step predecessor on AHK's explicit finite transition table.
The two sides choose in separate blocks, even when their agent indices interleave. -/
namespace ATL.FiniteCGS

private def profiles : {n : Nat} → (d : Fin n → Nat) →
    ((a : Fin n) → List (Fin (d a))) → List ((a : Fin n) → Fin (d a))
  | 0, _, _ => [fun a => Fin.elim0 a]
  | n+1, d, choices =>
    let tails := profiles (fun i : Fin n => d i.succ) (fun i => choices i.succ)
    (choices 0).flatMap fun head => tails.map fun tail => Fin.cases head tail

private theorem mem_profiles {n : Nat} (d : Fin n → Nat) (choices : (a : Fin n) → List (Fin (d a)))
    (j : (a : Fin n) → Fin (d a)) (legal : ∀ a, j a ∈ choices a) : j ∈ profiles d choices := by
  induction n with
  | zero =>
    have eq : j = (fun a => Fin.elim0 a) := funext fun a => Fin.elim0 a
    simp [profiles, eq]
  | succ n ih =>
    rw [profiles]
    apply List.mem_flatMap.mpr
    refine ⟨j 0, legal 0, List.mem_map.mpr ⟨fun i => j i.succ, ?_, ?_⟩⟩
    · exact ih _ _ _ (fun i => legal i.succ)
    · exact funext (Fin.cases rfl (fun _ => rfl))

variable {k q p : Nat} (S : FiniteCGS k q p)

private def sideProfiles (side : Fin k → Bool) (s : Fin q) :=
  profiles (S.moveCount s) fun a =>
    if side a then List.finRange (S.moveCount s a) else [⟨0, S.moves_pos s a⟩]

private theorem side_covers (side : Fin k → Bool) (s : Fin q)
    (j : (a : Fin k) → Fin (S.moveCount s a)) :
    ∃ h ∈ S.sideProfiles side s, ∀ a, side a = true → h a = j a := by
  let h (a : Fin k) : Fin (S.moveCount s a) :=
    if side a then j a else ⟨0, S.moves_pos s a⟩
  refine ⟨h, mem_profiles _ _ _ ?_, ?_⟩
  · intro a
    cases e : side a <;> simp [h, e, List.mem_finRange]
  · intro a e
    simp [h, e]

/-- Search for one coalition choice that reaches the target against every
opposing choice. Outside the enumerated side only a dummy action is stored. -/
def cpreBool (C : Fin k → Bool) (target : Fin q → Bool) (s : Fin q) : Bool :=
  (S.sideProfiles C s).any fun h =>
    (S.sideProfiles (fun a => !(C a)) s).all fun r =>
      target (S.transition s (fun a => if C a then h a else r a))

theorem cpreBool_correct (C : Fin k → Bool) (target : Fin q → Bool) (s : Fin q) :
    S.cpreBool C target s = true ↔ S.toModel.cpre (fun a => C a = true) (fun t => target t = true) s := by
  simp only [cpreBool, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h, _, wins⟩
    refine ⟨fun a _ => h a, fun j agree => ?_⟩
    obtain ⟨r, hr, covers⟩ := S.side_covers (fun a => !(C a)) s j
    have same : (fun a => if C a then h a else r a) = j := by
      funext a
      cases e : C a with
      | false => simpa [e] using covers a (by simp [e])
      | true =>
        simp [e]
        exact (agree a e).symm
    have hit := wins r hr
    rw [same] at hit
    exact hit
  · rintro ⟨m, wins⟩
    obtain ⟨j, ok⟩ := S.toModel.exists_completion _ s m
    obtain ⟨h, hh, covers⟩ := S.side_covers C s j
    refine ⟨h, hh, fun r _ => wins _ ?_⟩
    intro a ha
    change C a = true at ha
    simp [ha]
    exact (covers a ha).trans (ok a ha)

end ATL.FiniteCGS
