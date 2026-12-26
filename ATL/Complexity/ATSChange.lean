import ATL.Complexity.Numbering
import ATL.Model.Bisimulation
import ATL.Satisfiability.Input

/-! A change of both player and state coordinates. Preservation of
one-step forcing for every target transfers the two extremal fixed
points without a bound on strategy memory. -/
namespace ATL.Complexity.ATSChange
variable {A B S T P : Type}

def pull (f : B → A) : Formula A P → Formula B P
  | .atom a => .atom a
  | .neg u => .neg (pull f u)
  | .disj u v => .disj (pull f u) (pull f v)
  | .next C u => .next (fun a => C (f a)) (pull f u)
  | .always C u => .always (fun a => C (f a)) (pull f u)
  | .until C u v => .until (fun a => C (f a)) (pull f u) (pull f v)

variable {G : Game A S} {K : Game B T} {C : A → Prop} {D : B → Prop} {f : T → S}

def Step (G : Game A S) (K : Game B T) (C : A → Prop) (D : B → Prop) (f : T → S) :=
  ∀ (u : S → Prop) t, K.cpre D (fun s => u (f s)) t ↔ G.cpre C u (f t)

theorem Step.reverse (h : Step G K C D f) (g : S → T)
    (l : ∀ s, f (g s) = s) (r : ∀ t, g (f t) = t) : Step K G D C g := by
  intro u s
  simpa only [l,r] using (h (fun x => u (g x)) (g s)).symm

theorem Step.invariant (h : Step G K C D f) (u : S → Prop) (t : T)
    (ok : G.safe C u (f t)) : K.safe D (fun s => u (f s)) t := by
  refine K.safe_of_invariant D _ (fun s => G.safe C u (f s)) ?_ t ok
  intro s e
  have a := (G.safe_unfold _ _ _).mp e
  exact ⟨a.1,(h _ _).mpr a.2⟩

theorem Step.eventual (h : Step G K C D f) (u v : S → Prop) (t : T)
    (ok : K.reachUntil D (fun s => u (f s)) (fun s => v (f s)) t) :
    G.reachUntil C u v (f t) := by
  refine K.reachUntil_induction D _ _ (fun s => G.reachUntil C u v (f s)) ?_ ok
  intro s e
  apply (G.reachUntil_unfold _ _ _ _).mpr
  rcases e with hit | ⟨guard,force⟩
  · exact Or.inl hit
  · exact Or.inr ⟨guard,(h _ _).mp force⟩

variable {k q : Nat} (M : Model A S P) (N : Model (Fin k) (Fin q) P)
    (a : Numbering A k) (s : Numbering S q)

theorem truth (labels : ∀ i p, N.label i p ↔ M.label (s.decode i) p)
    (steps : ∀ C, Step M.toGame N.toGame C (fun i => C (a.decode i)) s.decode)
    (u : Formula A P) :
    N.Satisfies (pull a.decode u) = fun i => M.Satisfies u (s.decode i) := by
  induction u with
  | atom b => exact funext fun i => propext (labels i b)
  | neg u ih => simp only [pull,Model.Satisfies,ih]
  | disj u v ih jh => simp only [pull,Model.Satisfies,ih,jh]
  | next C u ih =>
    funext i
    apply propext
    rw [pull,N.satisfies_next_iff_cpre,M.satisfies_next_iff_cpre,ih]
    exact steps C _ _
  | always C u ih =>
    funext i
    apply propext
    rw [pull,Model.Satisfies,Model.Satisfies,ih]
    refine ⟨?_,(steps C).invariant _ _⟩
    intro w
    have r := (steps C).reverse s.encode s.decode_encode s.encode_decode
    have z := r.invariant (fun j => M.Satisfies u (s.decode j)) (s.decode i)
    simp only [Numbering.encode_decode,Numbering.decode_encode] at z
    exact z w
  | «until» C u v ih jh =>
    funext i
    apply propext
    rw [pull,Model.Satisfies,Model.Satisfies,ih,jh]
    refine ⟨(steps C).eventual _ _ _,?_⟩
    intro w
    have r := (steps C).reverse s.encode s.decode_encode s.encode_decode
    have z := r.eventual (fun j => M.Satisfies u (s.decode j))
      (fun j => M.Satisfies v (s.decode j)) (s.decode i)
    simp only [Numbering.encode_decode,Numbering.decode_encode] at z
    exact z w

end ATL.Complexity.ATSChange
