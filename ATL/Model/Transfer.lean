import ATL.Semantics

/-! Transfer between concurrent models with the same move alphabet. The
relation need only be preserved by joint moves at related states. Strategies
observe state histories, so the transfer chooses a consistent source history
for each target history, even when distinct profiles share a successor. -/
namespace ATL.Model
variable {Agent Act S T Atom : Type}

def ofTransition (legal : Nonempty Act) (δ : S → (Agent → Act) → S)
    (V : S → Atom → Prop) : Model Agent S Atom where
  Action _ _ := Act
  actionNonempty _ _ := legal
  next := δ
  label := V

private abbrev Move (A : Agent → Prop) (Act : Type) := (a : Agent) → A a → Act

private def agrees (A : Agent → Prop) (m : Move A Act) (j : Agent → Act) := ∀ a h, j a = m a h

/-- Pick one joint move which both respects the source strategy and explains
the observed target successor. The default only affects off-strategy histories. -/
private noncomputable def explain (legal : Nonempty Act) (δ : T → (Agent → Act) → T)
    (A : Agent → Prop) (m : Move A Act) (u v : T) : Agent → Act := by
  classical
  exact if h : ∃ j, agrees A m j ∧ δ u j = v then h.choose else fun _ => Classical.choice legal

private theorem explain_spec (legal : Nonempty Act) {δ : T → (Agent → Act) → T}
    {A : Agent → Prop} {m : Move A Act} {u v : T} (h : ∃ j, agrees A m j ∧ δ u j = v) :
    agrees A m (explain legal δ A m u v) ∧ δ u (explain legal δ A m u v) = v := by
  simpa only [explain, dif_pos h] using h.choose_spec

private noncomputable def liftHistory (legal : Nonempty Act) (σ : S → (Agent → Act) → S)
    (δ : T → (Agent → Act) → T) (A : Agent → Prop) (F : List S → S → Move A Act) (s : S) :
    List T → List S × S
  | [] => ([], s)
  | v :: past =>
    let q := liftHistory legal σ δ A F s past
    match past with
    | [] => ([], s)
    | u :: _ => (q.1 ++ [q.2], σ q.2 (explain legal δ A (F q.1 q.2) u v))

private theorem transfer_enforces (legal : Nonempty Act) {σ : S → (Agent → Act) → S}
    {δ : T → (Agent → Act) → T} {U : S → Atom → Prop} {V : T → Atom → Prop}
    (R : S → T → Prop) (step : ∀ s t, R s t → ∀ j, R (σ s j) (δ t j))
    (A : Agent → Prop) {s t} (start : R s t)
    {P : (Nat → S) → Prop} {Q : (Nat → T) → Prop}
    (respect : ∀ u v, (∀ i, R (u i) (v i)) → P u → Q v)
    (win : (ofTransition legal σ U).Enforces A s P) :
    (ofTransition legal δ V).Enforces A t Q := by
  obtain ⟨F, wins⟩ := win
  let lift := liftHistory legal σ δ A F s
  let G (past : List T) (v : T) := let q := lift (v :: past.reverse); F q.1 q.2
  refine ⟨G, fun path out => ?_⟩
  let q (i : Nat) := lift (path i :: (Game.past path i).reverse)
  let src i := (q i).2
  let j i := explain legal δ A (F (q i).1 (src i)) (path i) (path (i+1))
  have choices i : agrees A (F (q i).1 (src i)) (j i) ∧ δ (path i) (j i) = path (i+1) :=
    explain_spec legal (out.2 i)
  have update i : q (i+1) = ((q i).1 ++ [src i], σ (src i) (j i)) := by
    simp only [q, Game.past, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rfl
  have hist i : Game.past src i = (q i).1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Game.past, ih, update]
  have next i : src (i+1) = σ (src i) (j i) := congrArg Prod.snd (update i)
  have related i : R (src i) (path i) := by
    induction i with
    | zero => exact out.1 ▸ start
    | succ i ih => rw [next, ← (choices i).2]; exact step _ _ ih _
  apply respect src path related
  apply wins
  refine ⟨rfl, fun i => ?_⟩
  rw [hist]
  exact ⟨j i, (choices i).1, (next i).symm⟩

/-- Related states satisfy exactly the same ATL formulas, including nested
modalities under perfect recall. Joint moves need not be recoverable from a
successor state. -/
theorem satisfies_of_transition_relation (legal : Nonempty Act) {σ : S → (Agent → Act) → S}
    {δ : T → (Agent → Act) → T} {U : S → Atom → Prop} {V : T → Atom → Prop}
    (R : S → T → Prop) (step : ∀ s t, R s t → ∀ j, R (σ s j) (δ t j))
    (atoms : ∀ s t, R s t → ∀ z, U s z ↔ V t z) (f : Formula Agent Atom)
    {s t} (h : R s t) :
    (ofTransition legal σ U).Satisfies f s ↔ (ofTransition legal δ V).Satisfies f t := by
  have transfer {s t} (h : R s t) (A : Agent → Prop) {P : (Nat → S) → Prop} {Q : (Nat → T) → Prop}
      (agree : ∀ u v, (∀ i, R (u i) (v i)) → (P u ↔ Q v)) :
      (ofTransition legal σ U).Enforces A s P ↔ (ofTransition legal δ V).Enforces A t Q :=
    ⟨transfer_enforces legal R step A h (fun u v hr => (agree u v hr).mp),
     transfer_enforces legal (fun t s => R s t) (fun _ _ hr => step _ _ hr) A h
       (fun v u hr => (agree u v hr).mpr)⟩
  induction f generalizing s t with
  | atom z => exact atoms _ _ h z
  | neg f ih => exact not_congr (ih h)
  | disj f g ihf ihg => exact or_congr (ihf h) (ihg h)
  | next A f ih => exact transfer h A (fun u v hr => ih (hr 1))
  | always A f ih => exact transfer h A (fun u v hr => forall_congr' (fun i => ih (hr i)))
  | «until» A f g ihf ihg =>
    apply transfer h A
    intro u v hr
    exact exists_congr fun i => and_congr (ihg (hr i)) (forall_congr' fun j =>
      imp_congr_right (fun _ => ihf (hr j)))

end ATL.Model
