import ATL.Model.FiniteCGS

/-! SAT-023. A local action in a composite round contains a first
move and a continuation indexed by the observed successor state.
No agent receives a record of the joint action. -/
namespace ATL.Block
variable {A S : Type} (G D : Game A S)

noncomputable def compose : Game A S where
  Action s a := G.Action s a × ((t : S) → D.Action t a)
  actionNonempty s a := ⟨Classical.choice (G.actionNonempty s a),
    fun t => Classical.choice (D.actionNonempty t a)⟩
  next s j :=
    let t := G.next s (fun a => (j a).1)
    D.next t (fun a => (j a).2 t)

/-- Outsiders can realize every compatible continuation at the
actual successor. Their choices at other states are irrelevant. -/
theorem compose_pre (C : A → Prop) (Y : S → Prop) (s : S) :
    (compose G D).cpre C Y s ↔ G.cpre C (D.cpre C Y) s := by
  classical
  constructor
  · rintro ⟨m,h⟩
    refine ⟨fun a ha => (m a ha).1,fun j hj => ?_⟩
    let t := G.next s j
    refine ⟨fun a ha => (m a ha).2 t,fun k hk => ?_⟩
    let ext : (a : A) → (u : S) → D.Action u a := fun a u =>
      if e : t = u then e ▸ k a else Classical.choice (D.actionNonempty u a)
    let v : (a : A) → (compose G D).Action s a := fun a =>
      if ha : C a then m a ha else (j a,ext a)
    have first : (fun a => (v a).1) = j := by
      funext a
      by_cases ha : C a
      · simpa [v,ha] using (hj a ha).symm
      · simp [v,ha]
    have second : (fun a => (v a).2 t) = k := by
      funext a
      by_cases ha : C a
      · simpa [v,ha] using (hk a ha).symm
      · simp [v,ha,ext]
    have eq : (compose G D).next s v = D.next t k := by
      change D.next (G.next s (fun a => (v a).1))
        (fun a => (v a).2 (G.next s (fun b => (v b).1))) = _
      rw [first]
      exact congrArg (D.next t) second
    exact eq ▸ h v (fun a ha => by simp [v,ha])
  · rintro ⟨m,h⟩
    have choices (t : S) : ∃ u : D.CoalitionMove C t,
        D.cpre C Y t → ∀ j, D.Compatible C t u j → Y (D.next t j) := by
      by_cases e : D.cpre C Y t
      · obtain ⟨u,hu⟩ := e
        exact ⟨u,fun _ => hu⟩
      · exact ⟨fun a _ => Classical.choice (D.actionNonempty t a),fun f => (e f).elim⟩
    let u := fun t => Classical.choose (choices t)
    refine ⟨fun a ha => (m a ha,fun t => u t a ha),fun j hj => ?_⟩
    let k := fun a => (j a).1
    have hk : G.Compatible C s m k := fun a ha => congrArg Prod.fst (hj a ha)
    let t := G.next s k
    exact Classical.choose_spec (choices t) (h k hk) (fun a => (j a).2 t)
      (fun a ha => congrArg (fun v => v.2 t) (hj a ha))

def power (C : A → Prop) (Y : S → Prop) : Nat → S → Prop
  | 0 => Y
  | i+1 => G.cpre C (power C Y i)

noncomputable def plans : Nat → Game A S
  | 0 => { Action := fun _ _ => Unit, actionNonempty := fun _ _ => ⟨()⟩,
           next := fun s _ => s }
  | i+1 => compose G (plans i)

theorem plans_pre (C : A → Prop) (Y : S → Prop) (i : Nat) :
    (plans G i).cpre C Y = power G C Y i := by
  induction i with
  | zero =>
    funext s
    apply propext
    constructor
    · rintro ⟨m,h⟩
      obtain ⟨j,hj⟩ := (plans G 0).exists_completion C s m
      exact h j hj
    · exact fun h => ⟨fun _ _ => (),fun _ _ => h⟩
  | succ i ih =>
    funext s
    rw [plans,power,← ih]
    exact propext (compose_pre ..)

end ATL.Block
