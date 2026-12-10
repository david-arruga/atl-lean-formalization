import ATL.Game.Release

/-! The finite prefixes of Figure 6 in Laroussinie–Markey–Oreiby (2008),
§4.2.1. The index i : Fin n denotes the paper's positive level i.val + 1.
The initial pair can be chosen at any such level. -/
namespace ATL.ReleaseFamily

inductive Loc (n : Nat) where
  | zero
  | root (primed : Bool) (i : Fin n)
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq

inductive Atom where | a | b
  deriving DecidableEq

variable {n : Nat}

/-- The lower successor always belongs to the unprimed chain. -/
def lower (i : Fin n) : Loc n :=
  if h : i.val = 0 then .zero else .root false ⟨i.val - 1, by have := i.isLt; omega⟩

private def count : Loc n → Bool → Nat
  | .root true _, false => 4
  | .root .., _ => 3
  | _, _ => 1

/-- Player false is A1 (row); player true is A2 (column). Digits start at 0. -/
private def joint (s : Loc n) (x : Fin (count s false)) (y : Fin (count s true)) :
    (a : Bool) → Fin (count s a)
  | false => x
  | true => y

private def next (s : Loc n) (j : (a : Bool) → Fin (count s a)) : Loc n :=
  match s with
  | .zero => .zero
  | .a i => .a i
  | .b i => lower i
  | .root p i =>
    match (j false).val, (j true).val with
    | 0, 0 => .b i
    | 0, _ => lower i
    | 1, 0 => lower i
    | 1, _ => .a i
    | 2, 0 => .root p i
    | 2, _ => lower i
    | _, 0 => .b i
    | _, 1 => .root p i
    | _, _ => .a i

def model (n : Nat) : Model Bool (Loc n) Atom where
  Action s a := Fin (count s a)
  actionNonempty s a := ⟨⟨0, by cases s <;> cases a <;> simp [count] <;> split <;> decide⟩⟩
  next := next
  label s p := match s, p with
    | .root .., .a | .a _, .a | .b _, .b => True
    | _, _ => False

abbrev first : Bool → Prop := (· = false)

/-- The paper's strategic weak until a W b, in release form b R (a ∨ b). -/
def Wins (s : Loc n) := (model n).release first (fun t => (model n).label t .b)
  (fun t => (model n).label t .a ∨ (model n).label t .b) s

private theorem first_cpre (s : Loc n) (P : Loc n → Prop) :
    (model n).cpre first P s ↔ ∃ x, ∀ y, P (next s (joint s x y)) := by
  constructor
  · rintro ⟨m, force⟩
    exact ⟨m false rfl, fun y => force (joint s (m false rfl) y) (by rintro _ rfl; rfl)⟩
  · rintro ⟨x, force⟩
    let m : (model n).CoalitionMove first s := fun a ha => ha ▸ x
    refine ⟨m, fun j agree => ?_⟩
    have same : joint s x (j true) = j := by
      funext a
      cases a with
      | false => exact (agree false rfl).symm
      | true => rfl
    exact same ▸ force (j true)

/-- The fourth row has only b_i, the primed root itself and a_i as outcomes. -/
theorem primed_wins (i : Fin n) : Wins (.root true i) := by
  let I : Loc n → Prop
    | .root p _ => p = true
    | .a _ | .b _ => True
    | .zero => False
  apply (model n).release_of_postfixed _ _ _ I _ _ rfl
  intro s active
  cases s with
  | zero => contradiction
  | b k => exact ⟨.inr trivial, .inl trivial⟩
  | a k => exact ⟨.inl trivial, .inr ((first_cpre _ I).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, fun _ => trivial⟩)⟩
  | root p k =>
    change p = true at active
    subst p
    refine ⟨.inl trivial, .inr ((first_cpre _ I).mpr ⟨⟨3, Nat.lt_succ_self 3⟩, ?_⟩)⟩
    intro y
    have small : y.val < 3 := y.isLt
    have choices : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
    rcases choices with h | h | h <;> simp [next, joint, h, I]

theorem zero_loses : ¬ Wins (Loc.zero : Loc n) := by
  intro win
  exact ((model n).release_postfixed win).1.elim id id

/-- Each of the three ordinary rows has a reply going one level down.
This is a response to a proposed move, not a simultaneous uniform strategy. -/
private theorem lower_reply (i : Fin n) (x : Fin 3) :
    ∃ y : Fin 3, next (.root false i) (joint _ x y) = lower i := by
  if e : x.val = 0 then exact ⟨1, by simp [next, joint, e]⟩
  else if e' : x.val = 1 then exact ⟨0, by simp [next, joint, e']⟩
  else
    have two : x.val = 2 := by omega
    exact ⟨1, by simp [next, joint, two]⟩

theorem unprimed_loses (i : Fin n) : ¬ Wins (.root false i) := by
  have descend (k : Fin n) (win : Wins (.root false k)) : Wins (lower k) := by
    have keep := ((model n).release_postfixed win).2.resolve_left id
    obtain ⟨x, force⟩ := (first_cpre _ Wins).mp keep
    obtain ⟨y, eq⟩ := lower_reply k x
    exact eq ▸ force y
  intro win
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact zero_loses (descend _ win)
    | succ k ih =>
      apply ih
      have eq : lower k.succ = .root false k.castSucc := by simp [lower]; rfl
      exact eq ▸ descend _ win

/-- The effective row choices from a root. Every ordinary row permits the
lower state; the extra row at a primed root has no such outcome. -/
theorem cpre_first_root (p : Bool) (i : Fin n) (P : Loc n → Prop) :
    (model n).cpre first P (.root p i) ↔
      (P (lower i) ∧ (P (.b i) ∨ P (.a i) ∨ P (.root p i))) ∨
      (p = true ∧ P (.b i) ∧ P (.root p i) ∧ P (.a i)) := by
  rw [first_cpre]
  cases p <;> simp only [count, Fin.exists_fin_succ, Fin.forall_fin_succ,
    Fin.exists_fin_zero, Fin.forall_fin_zero, next, joint, Fin.val_zero, Fin.val_succ] <;> grind

/-- Column choice is made without observing the first player's choice. -/
private theorem second_cpre (s : Loc n) (P : Loc n → Prop) :
    (model n).cpre (fun a => a = true) P s ↔ ∃ y, ∀ x, P (next s (joint s x y)) := by
  constructor
  · rintro ⟨m, force⟩
    exact ⟨m true rfl, fun x => force (joint s x (m true rfl)) (by rintro _ rfl; rfl)⟩
  · rintro ⟨y, force⟩
    let m : (model n).CoalitionMove (fun a => a = true) s := fun a ha => ha ▸ y
    refine ⟨m, fun j agree => ?_⟩
    have same : joint s (j false) y = j := by
      funext a
      cases a with
      | false => rfl
      | true => exact (agree true rfl).symm
    exact same ▸ force (j false)

/-- The third column already guarantees precisely the lower and a states.
The additional fourth-row outcome in the second column cannot improve
the second player's guarantees. -/
theorem cpre_second_root (p : Bool) (i : Fin n) (P : Loc n → Prop) :
    (model n).cpre (fun a => a = true) P (.root p i) ↔
      P (lower i) ∧ (P (.a i) ∨ (P (.b i) ∧ P (.root p i))) := by
  rw [second_cpre]
  cases p <;> simp only [count, Fin.exists_fin_succ, Fin.forall_fin_succ,
    Fin.exists_fin_zero, Fin.forall_fin_zero, next, joint, Fin.val_zero, Fin.val_succ] <;> grind

/-- The four coalitions on the two players. -/
inductive Team where | nobody | row | column | both

def Team.members : Team → Bool → Prop
  | .nobody => fun _ => False
  | .row => first
  | .column => (· = true)
  | .both => fun _ => True

theorem team_exists (C : Bool → Prop) : ∃ t : Team, t.members = C := by
  classical
  by_cases a : C false <;> by_cases b : C true
  · exact ⟨.both, funext fun v => propext (by cases v <;> simp [Team.members, a, b])⟩
  · exact ⟨.row, funext fun v => propext (by cases v <;> simp [Team.members, first, a, b])⟩
  · exact ⟨.column, funext fun v => propext (by cases v <;> simp [Team.members, a, b])⟩
  · exact ⟨.nobody, funext fun v => propext (by cases v <;> simp [Team.members, a, b])⟩

def Team.pre (t : Team) (p : Bool) (L A B S : Prop) : Prop := match t with
  | .nobody => L ∧ A ∧ B ∧ S
  | .row => (L ∧ (B ∨ A ∨ S)) ∨ (p = true ∧ B ∧ S ∧ A)
  | .column => L ∧ (A ∨ (B ∧ S))
  | .both => L ∨ A ∨ B ∨ S

theorem root_pre (t : Team) (p : Bool) (i : Fin n) (P : Loc n → Prop) :
    (model n).cpre t.members P (.root p i) ↔
      t.pre p (P (lower i)) (P (.a i)) (P (.b i)) (P (.root p i)) := by
  have profiles (j : (a : Bool) → (model n).Action (.root p i) a) :
      j = joint _ (j false) (j true) := funext fun a => by cases a <;> rfl
  cases t with
  | row => exact cpre_first_root .. 
  | column => exact cpre_second_root ..
  | nobody =>
    simp only [Team.members]
    rw [(model n).cpre_empty_iff]
    have eq : (∀ j, P ((model n).next (.root p i) j)) ↔ ∀ x y, P (next _ (joint (.root p i) x y)) :=
      ⟨fun h x y => h _, fun h j => by rw [profiles j]; exact h _ _⟩
    rw [eq]
    cases p <;> simp only [Team.pre, count, Fin.forall_fin_succ, Fin.forall_fin_zero,
      next, joint, Fin.val_zero, Fin.val_succ] <;> grind
  | both =>
    simp only [Team.members]
    rw [(model n).cpre_all_iff]
    have eq : (∃ j, P ((model n).next (.root p i) j)) ↔ ∃ x y, P (next _ (joint (.root p i) x y)) :=
      ⟨fun ⟨j,h⟩ => ⟨_, _, profiles j ▸ h⟩, fun ⟨x,y,h⟩ => ⟨_,h⟩⟩
    rw [eq]
    cases p <;> simp only [Team.pre, count, Fin.exists_fin_succ, Fin.exists_fin_zero,
      next, joint, Fin.val_zero, Fin.val_succ] <;> grind

private theorem fixed_succ (C : Bool → Prop) (P : Loc n → Prop) (s u : Loc n)
    (step : ∀ j, (model n).next s j = u) : (model n).cpre C P s ↔ P u := by
  constructor
  · rintro ⟨m, force⟩
    obtain ⟨j,hj⟩ := (model n).exists_completion C s m
    exact step j ▸ force j hj
  · intro h
    exact ⟨fun a _ => Classical.choice ((model n).actionNonempty s a), fun j _ => step j ▸ h⟩

theorem a_pre (C : Bool → Prop) (P : Loc n → Prop) (i : Fin n) :
    (model n).cpre C P (.a i) ↔ P (.a i) := fixed_succ C P _ _ (fun _ => rfl)

theorem b_pre (C : Bool → Prop) (P : Loc n → Prop) (i : Fin n) :
    (model n).cpre C P (.b i) ↔ P (lower i) := fixed_succ C P _ _ (fun _ => rfl)

theorem lower_ne_root (p : Bool) (i : Fin n) : lower i ≠ .root p i := by
  unfold lower
  split
  · simp
  · intro eq; cases Loc.root.inj eq with | intro _ e => have := congrArg Fin.val e; simp at this; omega

/-- The outstanding bounded-agreement statement of Lemma 4.5 on the
top pair of every positive-height prefix suffices for non-definability. -/
theorem no_definition_of_top_agreement
    (small : ∀ (k : Nat) (f : Formula Bool Atom), f.nodeCount ≤ k+1 →
      ((model (k+1)).Satisfies f (.root false (Fin.last k)) ↔
       (model (k+1)).Satisfies f (.root true (Fin.last k)))) :
    ¬ ∃ f : Formula Bool Atom, ∀ (n : Nat) (s : Loc n), (model n).Satisfies f s ↔ Wins s := by
  rintro ⟨f, represents⟩
  let i := Fin.last f.nodeCount
  have yes := (represents _ (.root true i)).mpr (primed_wins i)
  have both := small f.nodeCount f (Nat.le_succ _)
  exact unprimed_loses i ((represents _ (.root false i)).mp (both.mpr yes))

end ATL.ReleaseFamily
