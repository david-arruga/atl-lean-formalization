import ATL.Model.FiniteCGS

/-! Executable one-step predecessor on AHK's explicit finite transition table.
The two sides choose in separate blocks, even when their agent indices interleave. -/
namespace ATL.FiniteCGS

/-- Enumerate joint profiles in player order, with the last player varying fastest. -/
def profiles : {n : Nat} → (d : Fin n → Nat) →
    ((a : Fin n) → List (Fin (d a))) → List ((a : Fin n) → Fin (d a))
  | 0, _, _ => [fun a => Fin.elim0 a]
  | n+1, d, choices =>
    let tails := profiles (fun i : Fin n => d i.succ) (fun i => choices i.succ)
    (choices 0).flatMap fun head => tails.map fun tail => Fin.cases head tail

theorem mem_profiles {n : Nat} (d : Fin n → Nat) (choices : (a : Fin n) → List (Fin (d a)))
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
  let replies := S.sideProfiles (fun a => !(C a)) s
  (S.sideProfiles C s).any fun h =>
    replies.all fun r =>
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

/-- Product of local action counts, with the empty product equal to one. -/
def actionProduct : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n+1, sizes => sizes 0 * actionProduct (fun i : Fin n => sizes i.succ)

private theorem flatMap_length_const {α β} (xs : List α) (f : α → List β) (n : Nat)
    (len : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, len, Nat.succ_mul, Nat.add_comm]

private theorem profiles_length {n} (d : Fin n → Nat) (choices : (a : Fin n) → List (Fin (d a))) :
    (profiles d choices).length = actionProduct (fun a => (choices a).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [profiles, actionProduct]
    apply flatMap_length_const
    intro a
    rw [List.length_map]
    exact ih _ _

/-- All legal full action profiles at one state of the explicit table. -/
def jointProfiles (s : Fin q) := profiles (S.moveCount s) fun a => List.finRange (S.moveCount s a)

theorem mem_jointProfiles (s : Fin q) (j : (a : Fin k) → Fin (S.moveCount s a)) :
    j ∈ S.jointProfiles s := mem_profiles _ _ _ (fun a => List.mem_finRange (j a))

theorem length_jointProfiles (s : Fin q) :
    (S.jointProfiles s).length = actionProduct (S.moveCount s) := by
  simp [jointProfiles, profiles_length]

private theorem product_split {n} (d : Fin n → Nat) (C : Fin n → Bool) :
    actionProduct (fun a => if C a then d a else 1) *
      actionProduct (fun a => if !(C a) then d a else 1) = actionProduct d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => d i.succ) (fun i => C i.succ)
    simp only [actionProduct]
    cases e : C 0 <;> simp [e, ← tail, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]

private theorem side_length (C : Fin k → Bool) (s : Fin q) :
    (S.sideProfiles C s).length = actionProduct (fun a => if C a then S.moveCount s a else 1) := by
  rw [sideProfiles, profiles_length]
  congr 1
  funext a
  cases e : C a <;> simp [e]

/-- Count tests up to and including the first failing reply, if any. -/
private def scanReplies {α} (test : α → Bool) : List α → Bool × Nat
  | [] => (true, 0)
  | r :: rs => if test r then
      let tail := scanReplies test rs
      (tail.1, tail.2 + 1)
    else (false, 1)

private theorem scanReplies_spec {α} (test : α → Bool) (rs : List α) :
    (scanReplies test rs).1 = rs.all test ∧ (scanReplies test rs).2 ≤ rs.length := by
  induction rs with
  | nil => simp [scanReplies]
  | cons r rs ih => cases e : test r <;> simp [scanReplies, e, ih.1, ih.2]

private def scanChoices {α β} (test : α → β → Bool) (rs : List β) : List α → Bool × Nat
  | [] => (false, 0)
  | h :: hs =>
    let row := scanReplies (test h) rs
    if row.1 then row else
      let tail := scanChoices test rs hs
      (tail.1, row.2 + tail.2)

private theorem scanChoices_spec {α β} (test : α → β → Bool) (rs : List β) (hs : List α) :
    (scanChoices test rs hs).1 = hs.any (fun h => rs.all (test h)) ∧
    (scanChoices test rs hs).2 ≤ hs.length * rs.length := by
  induction hs with
  | nil => simp [scanChoices]
  | cons h hs ih =>
    have row := scanReplies_spec (test h) rs
    cases e : (scanReplies (test h) rs).1 with
    | false =>
      simpa [scanChoices, e, ← row.1, ih.1, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add row.2 ih.2
    | true =>
      simp [scanChoices, e, ← row.1, Nat.succ_mul]
      omega

/-- Instrumented predecessor: result and number of calls to the transition function. -/
def cpreStats (C : Fin k → Bool) (target : Fin q → Bool) (s : Fin q) : Bool × Nat :=
  scanChoices (fun h r => target (S.transition s (fun a => if C a then h a else r a)))
    (S.sideProfiles (fun a => !(C a)) s) (S.sideProfiles C s)

/-- Short circuiting visits at most one table's worth of entries at the state. -/
theorem cpreStats_spec (C : Fin k → Bool) (target : Fin q → Bool) (s : Fin q) :
    (S.cpreStats C target s).1 = S.cpreBool C target s ∧
    (S.cpreStats C target s).2 ≤ actionProduct (S.moveCount s) := by
  have spec := scanChoices_spec
    (fun h r => target (S.transition s (fun a => if C a then h a else r a)))
    (S.sideProfiles (fun a => !(C a)) s) (S.sideProfiles C s)
  refine ⟨spec.1, ?_⟩
  have bound := spec.2
  rw [S.side_length, S.side_length, product_split] at bound
  exact bound

end ATL.FiniteCGS
