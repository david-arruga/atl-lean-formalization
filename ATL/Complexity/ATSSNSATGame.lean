import ATL.Complexity.ATSSNSATLanding

/-! Indexed proposals for the SNSAT game. The challenger selects a
clause or an earlier question. The coalition proposes all local bits
and guesses all previous answers before the challenge is known. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p)

def rootProposal (r : Fin p) : (a : Player m p) → Action n a → State n p → Bool
  | none, c => challenger r (test x r c)
  | some a, d => permits x r a d

def allowed (s : State n p) (a : Player m p) (d : Action n a) (t : State n p) : Bool :=
  match s with
  | .root r => rootProposal x r a d t
  | .negative r => decide (t = .middle r)
  | .middle r => decide (t = .root r)
  | .pattern r j b => decide (t = .pattern r j b)

abbrev Profile (m n p : Nat) := (a : Player m p) → Action n a

def resolve (s : State n p) (j : Profile m n p) : State n p :=
  match s with
  | .root r => land x r (fun a => j (some a)) (test x r (j none))
  | .negative r => .middle r
  | .middle r => .root r
  | .pattern r l b => .pattern r l b

theorem singleton (s : State n p) (j : Profile m n p) (t : State n p) :
    (∀ a, allowed x s a (j a) t = true) ↔ t = resolve x s j := by
  cases s with
  | root r =>
    refine Iff.trans ?_ (land_spec x r (fun a => j (some a)) (test x r (j none)) t)
    constructor
    · exact fun h => ⟨h none,fun a => h (some a)⟩
    · rintro ⟨h,g⟩ a
      cases a with
      | none => exact h
      | some a => exact g a
  | negative r | middle r | pattern r _ _ =>
    simp only [allowed,decide_eq_true_eq,resolve]
    exact ⟨fun h => h none,fun h _ => h⟩

def system : IndexedATS (Player m p) (State n p) (Fin 2) where
  Choice _ a := Action n a
  available _ a := by
    cases a with
    | none => exact ⟨Sum.inl ⟨0,x.positive⟩⟩
    | some _ => exact ⟨false⟩
  allows s a v t := allowed x s a v t = true
  resolve := resolve x
  singleton := singleton x
  label s i := label x s i = true

def play (v : Var m p → Bool) (c : Challenge n p) : Profile m n p
  | none => c
  | some a => v a

theorem step (r : Fin p) (T : State n p → Prop) :
    (system x).toModel.cpre coalition T (.root r) ↔
      ∃ v, ∀ c, T (land x r v (test x r c)) := by
  constructor
  · rintro ⟨p,h⟩
    let v := fun i : Var m _ => (p (some i) trivial : Bool)
    refine ⟨v,fun c => h (play v c) ?_⟩
    intro a e
    cases a with
    | none => exact False.elim e
    | some _ => rfl
  · rintro ⟨v,h⟩
    refine ⟨fun a => match a with
      | none => fun e => False.elim e
      | some i => fun _ => v i,?_⟩
    intro j e
    have u : (fun a => (j (some a) : Bool)) = v := funext fun a => e (some a) trivial
    change T (land x r (fun a => j (some a)) (test x r (j none)))
    rw [u]
    exact h _

theorem root_step (r : Fin p) (T : State n p → Prop) :
    (system x).toModel.cpre coalition T (.root r) ↔
      ∃ v, (∀ j, T (.pattern r j (bits x r j v))) ∧
        ∀ u : Fin p, u.val < r.val → T (sign u (v (.inr u))) := by
  rw [step]
  apply exists_congr
  intro v
  constructor
  · intro h
    refine ⟨fun j => h (.inl j),fun u lt => ?_⟩
    have e := h (.inr u)
    rw [test,if_pos lt,land] at e
    exact e
  · rintro ⟨a,b⟩ c
    cases c with
    | inl j => exact a j
    | inr u =>
      rw [test]
      split
      · exact b _ (by assumption)
      · exact a _

end ATL.Complexity.ATSSNSAT
