import ATL.Completeness.UnfoldLabels
import ATL.Completeness.InfinitePlay

/-! Realization at every address of the final tree, Goranko and van
Drimmelen, Lemmas 41–42. The component number counts leaf crossings,
not rounds of simultaneous play. -/
namespace ATL.FinalTree
open NormalForm NormalForm.ExtendedClosure LabelledTree
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}
variable (initial : Gamma p x)

abbrev Has (e : NormalForm (Fin n) Atom) (a : Address x) := displays (label initial a) e

/-- On every play from every node, a component for each listed
eventuality actually starts at some finite time, independently of labels
and strategic choices. This includes starts inside a component. -/
theorem scheduled_on_play {e} (member : e ∈ agenda x) (a : Address x) (play : Nat → Joint x) :
    ∃ i r g, atNode initial (InfinitePlay.node a play i) = (r, .leaf g) ∧ turn x r = some e := by
  let cursor i := atNode initial (InfinitePlay.node a play i)
  have step i : cursor (i+1) = advance (cursor i) (play i) := by
    simp only [cursor, InfinitePlay.node_succ, atNode]
  have exitTree (r : Nat) (t : Tree p x) (i : Nat) (h : cursor i = (r,t)) :
      ∃ j ≥ i, ∃ g, cursor j = (r, .leaf g) := by
    induction t generalizing i with
    | leaf g => exact ⟨i, Nat.le_refl _, g, h⟩
    | fork g b ih =>
      obtain ⟨j, hj, g', he⟩ := ih (play i) (i+1) (by rw [step, h]; rfl)
      exact ⟨j, by omega, g', he⟩
  generalize eq : cursor 0 = cur
  obtain ⟨r,t⟩ := cur
  have reachRound (d : Nat) : ∃ i g, cursor i = (r+d, .leaf g) := by
    induction d with
    | zero =>
      obtain ⟨i, _, g, h⟩ := exitTree r t 0 eq
      exact ⟨i,g,h⟩
    | succ d ih =>
      obtain ⟨i,g,h⟩ := ih
      obtain ⟨j, _, g', he⟩ := exitTree (r+d+1) (children p x (r+d) g (play i)) (i+1)
        (by rw [step,h]; rfl)
      exact ⟨j,g',he⟩
  obtain ⟨d, scheduled⟩ := turn_returns member r
  obtain ⟨i,g,h⟩ := reachRound d
  exact ⟨i,r+d,g,h,scheduled⟩

private abbrev Reach (C : Control (Joint x)) (P Q : Gamma p x → Prop) (a : Address x) :=
  InfinitePlay.Wins C a (InfinitePlay.Until (fun s => P (label initial s)) (fun s => Q (label initial s)))

private def Matches (r : Nat) (a : Address x) : Tree p x → Prop
  | .leaf _ => True
  | .fork _ b => ∀ j, atNode initial (j :: a) = (r, b j)

/-- Transfer a finite winning plan to the infinite tree. The same label is
seen at the current address. If the finite tree branches, each child has
the specified cursor. At a finite leaf the target is already reached. -/
private theorem lift_plan (C : Control (Joint x)) (P Q : Gamma p x → Prop) (r : Nat)
    (t : Tree p x) (a : Address x) (root : label initial a = t.root)
    (childrenMatch : Matches initial r a t)
    (plan : Forces C t (UntilOn P Q)) : Reach initial C P Q a := by
  induction t generalizing a with
  | leaf s =>
    apply InfinitePlay.until_now
    have := (forces_leaf ..).mp plan
    simpa [root, LabelledTree.root, UntilOn] using this
  | fork s b ih =>
    rcases (forces_until_fork ..).mp plan with now | ⟨guard, c, win⟩
    · apply InfinitePlay.until_now
      exact root ▸ now
    · apply InfinitePlay.until_step C (show P (label initial a) from root ▸ guard)
      refine ⟨c, fun j hj => ih j (j :: a) ?_ ?_ (win j hj)⟩
      · exact congrArg (fun q : Cursor p x => q.2.root) (childrenMatch j)
      · have childEq := childrenMatch j
        cases eq : b j with
        | leaf => trivial
        | fork g bs =>
          intro u
          change advance (atNode initial (j :: a)) u = (r, bs u)
          rw [childEq, eq]; rfl

private theorem global_eventuality (e : NormalForm (Fin n) Atom) (eventual : e.fulfilment.isSome)
    (C : Control (Joint x)) (P Q : Gamma p x → Prop)
    (localPlan : ∀ t : Tree p x, Realizes (hk x) displays t e → Forces C t (UntilOn P Q))
    (unfolding : ∀ a, Has initial e a → Q (label initial a) ∨ (P (label initial a) ∧
      ∃ c, ∀ j, C.allows c j → Has initial e (j :: a))) (a : Address x) (he : Has initial e a) :
    Reach initial C P Q a := by
  let W := Reach initial C P Q
  have waitInside (r : Nat)
      (atLeaf : ∀ a g, atNode initial a = (r, .leaf g) → Has initial e a → W a)
      (t : Tree p x) (u) (eq : atNode initial u = (r,t)) (mem : Has initial e u) : W u := by
    induction t generalizing u with
    | leaf g => exact atLeaf u g eq mem
    | fork g b ih =>
      rcases unfolding u mem with now | ⟨guard, c, carry⟩
      · exact InfinitePlay.until_now C now
      · exact InfinitePlay.until_step C guard ⟨c, fun j hj =>
          ih j (j :: u) (by simp only [atNode, eq, advance]) (carry j hj)⟩
  have atTurn (r d : Nat) (turnEq : turn x (r + d) = some e) (u g)
      (eq : atNode initial u = (r, .leaf g)) (mem : Has initial e u) : W u := by
    induction d generalizing r u g with
    | zero =>
      have root : label initial u = g := congrArg (fun q : Cursor p x => q.2.root) eq
      have pr := component_realizes (by simpa using turnEq) (root ▸ mem : displays g e)
      exact lift_plan initial C P Q (r+1) (.fork g (children p x r g)) u root
        (fun j => by simp only [atNode, eq, advance]) (localPlan _ pr)
    | succ d ih =>
      rcases unfolding u mem with now | ⟨guard, c, carry⟩
      · exact InfinitePlay.until_now C now
      · apply InfinitePlay.until_step C guard
        refine ⟨c, fun j hj => waitInside (r+1) ?_ (children p x r g j) (j :: u) ?_ (carry j hj)⟩
        · intro v h ev hv
          exact ih (r+1) (by rwa [show r+1+d = r+(d+1) by omega]) v h ev hv
        · simp only [atNode, eq, advance]
  generalize hcur : atNode initial a = cur
  obtain ⟨r,t⟩ := cur
  obtain ⟨d, scheduled⟩ := turn_returns (List.mem_filter.mpr ⟨he.choose, eventual⟩ : e ∈ agenda x) r
  exact waitInside r (atTurn r d scheduled) t a hcur he

/-- Lemma 41 for strong until. The guard holds strictly before the target
on every infinite play compatible with the one witnessing strategy. -/
theorem realizes_until (A : Fin n → Prop) (φ ψ : NormalForm (Fin n) Atom) (a : Address x)
    (mem : Has initial (.until false A φ ψ) a) :
    InfinitePlay.Wins (coalition (hk x) A) a (InfinitePlay.Until (Has initial φ) (Has initial ψ)) := by
  apply global_eventuality initial (.until false A φ ψ) (by rfl) _ (fun g => displays g φ)
    (fun g => displays g ψ) (fun _ => id) _ a mem
  intro u hu
  rcases unfold_until _ hu with now | ⟨guard, later⟩
  · exact .inl now
  · exact .inr ⟨guard, (local_at initial u).positive A _ later⟩

/-- Lemma 41 for negated safety. The choice at each history is a response
function on the coalition's candidate moves. -/
theorem realizes_negAlways (A : Fin n → Prop) (φ : NormalForm (Fin n) Atom) (a : Address x)
    (mem : Has initial (.always true A φ) a) :
    InfinitePlay.Wins (response (hk x) A) a (InfinitePlay.Until (fun _ => True) (Has initial φ.dual)) := by
  apply global_eventuality initial (.always true A φ) (by rfl) _ (fun _ => True)
    (fun g => displays g φ.dual) (fun _ => id) _ a mem
  intro u hu
  rcases unfold_negAlways _ hu with now | later
  · exact .inl now
  · exact .inr ⟨trivial, (response_step ..).mpr ((local_at initial u).negative A _ later)⟩

/-- Lemma 42 for positive safety. -/
theorem realizes_always (A : Fin n → Prop) (φ : NormalForm (Fin n) Atom) (a : Address x)
    (mem : Has initial (.always false A φ) a) :
    InfinitePlay.Wins (coalition (hk x) A) a (fun path => ∀ i, Has initial φ (path i)) := by
  have step u (hu : Has initial (.always false A φ) u) := unfold_always _ hu
  obtain ⟨F, win⟩ := InfinitePlay.invariant (coalition (hk x) A) (safe := Has initial φ)
    (release := fun _ => False) (fun u hu => ⟨(step u hu).1,
      .inr ((local_at initial u).positive A _ (step u hu).2)⟩) mem
  exact ⟨F, fun play allowed i => win play allowed i (by simp)⟩

/-- Lemma 42 for negative until. Whenever the target occurs, a dual guard
must have occurred strictly earlier. -/
theorem realizes_negUntil (A : Fin n → Prop) (φ ψ : NormalForm (Fin n) Atom) (a : Address x)
    (mem : Has initial (.until true A φ ψ) a) :
    InfinitePlay.Wins (response (hk x) A) a
      (fun path => ∀ i, Has initial ψ (path i) → ∃ j < i, Has initial φ.dual (path j)) := by
  have step u (hu : Has initial (.until true A φ ψ) u) := unfold_negUntil _ hu
  obtain ⟨F, win⟩ := InfinitePlay.invariant (response (hk x) A) (safe := Has initial ψ.dual)
    (release := Has initial φ.dual) (fun u hu => ⟨(step u hu).1, ((step u hu).2).imp_right
      (fun later => (response_step ..).mpr ((local_at initial u).negative A (.until false A φ ψ) later))⟩) mem
  refine ⟨F, fun play allowed i h => Classical.byContradiction (fun no => ?_)⟩
  have dual := win play allowed i (fun j hj hj' => no ⟨j,hj,hj'⟩)
  obtain ⟨v, read⟩ := valuation_of_maximal (label initial (InfinitePlay.node a play i))
  have pos := (eval_generator h.choose v).mp ((read _).mp h.choose_spec)
  have neg := (eval_generator dual.choose v).mp ((read _).mp dual.choose_spec)
  exact (propEval_dual ..).mp neg pos

end ATL.FinalTree
