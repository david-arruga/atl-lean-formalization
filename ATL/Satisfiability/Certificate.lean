import ATL.Satisfiability.Tautology
import ATL.Completeness.FiniteModel

namespace ATL

/-- Finite proof trees for the Hilbert calculus. Rule parameters specify
the formulas whose proofs must be supplied by the children. -/
inductive Certificate (k p : Nat) where
  | taut (f : InputFormula k p)
  | bottom (c : Vector Bool k)
  | top (c : Vector Bool k)
  | grand (f : InputFormula k p)
  | superadd (c d : Vector Bool k) (f g : InputFormula k p)
  | fpAlways (c : Vector Bool k) (f : InputFormula k p)
  | gfp (c : Vector Bool k) (f t : InputFormula k p)
  | fpUntil (c : Vector Bool k) (f g : InputFormula k p)
  | lfp (c : Vector Bool k) (f g t : InputFormula k p)
  | mp (a b : InputFormula k p) (premise implication : Certificate k p)
  | nextMono (c : Vector Bool k) (a b : InputFormula k p) (premise : Certificate k p)
  | necessitate (premise : Certificate k p)

namespace Certificate
open InputFormula
variable {k p : Nat}

private def imp (a b : InputFormula k p) : InputFormula k p := .disj (.neg a) b
private def conj (a b : InputFormula k p) : InputFormula k p := .neg (.disj (.neg a) (.neg b))
private def equiv (a b : InputFormula k p) : InputFormula k p := conj (imp a b) (imp b a)
private def topF (base : Fin p) : InputFormula k p := .disj (.atom base) (.neg (.atom base))
private def empty : Vector Bool k := Vector.replicate k false
private def full : Vector Bool k := Vector.replicate k true
private def union (c d : Vector Bool k) := Vector.ofFn fun i : Fin k => c[i.val] || d[i.val]
private def allStates (a : InputFormula k p) := InputFormula.always empty a

private theorem empty_eq : members (empty : Vector Bool k) = fun _ => False := by
  funext a
  simp [members, empty]
private theorem full_eq : members (full : Vector Bool k) = fun _ => True := by
  funext a
  simp [members, full]
private theorem union_eq (c d : Vector Bool k) :
    members (union c d) = fun a => members c a ∨ members d a := by
  funext a
  simp [members, union]

/-- Every successful return carries its derivation. The proof component is erased
during execution. Failure means that this tree cannot justify its claimed steps. -/
def check (base : Fin p) : Certificate k p →
    Option { f : InputFormula k p // Derivable base f.decode }
  | .taut f =>
    if h : f.isTautology = true then some ⟨f, f.derivable_of_isTautology base h⟩ else none
  | .bottom c => some ⟨.neg (.next c (.neg (topF base))), .bottom (members c)⟩
  | .top c => some ⟨.next c (topF base), .top (members c)⟩
  | .grand f => some ⟨imp (.neg (.next empty (.neg f))) (.next full f), by
      simpa only [imp, decode, empty_eq, full_eq, Formula.imp] using Derivable.grand (p := base) f.decode⟩
  | .superadd c d f g =>
    if h : ∀ i : Fin k, c[i.val] = true → d[i.val] = true → False then
      some ⟨imp (conj (.next c f) (.next d g)) (.next (union c d) (conj f g)), by
        simpa only [imp, conj, decode, union_eq, Formula.imp, Formula.conj] using
          Derivable.superadd (p := base) (members c) (members d) f.decode g.decode h⟩
    else none
  | .fpAlways c f => some ⟨equiv (.always c f) (conj f (.next c (.always c f))),
      .fpAlways (members c) f.decode⟩
  | .gfp c f t => some ⟨imp (allStates (imp t (conj f (.next c t))))
        (allStates (imp t (.always c f))), by
      simpa only [imp, conj, allStates, decode, empty_eq, Formula.imp, Formula.conj, Formula.everywhere]
        using Derivable.gfp (p := base) (members c) f.decode t.decode⟩
  | .fpUntil c f g => some ⟨equiv (.until c f g) (.disj g (conj f (.next c (.until c f g)))),
      .fpUntil (members c) f.decode g.decode⟩
  | .lfp c f g t => some ⟨imp (allStates (imp (.disj g (conj f (.next c t))) t))
        (allStates (imp (.until c f g) t)), by
      simpa only [imp, conj, allStates, decode, empty_eq, Formula.imp, Formula.conj, Formula.everywhere]
        using Derivable.lfp (p := base) (members c) f.decode g.decode t.decode⟩
  | .mp a b first second => do
    let x ← check base first
    let y ← check base second
    if h : x.val = a ∧ y.val = imp a b then
      return ⟨b, by
        have hx := x.property
        have hy := y.property
        rw [h.1] at hx
        rw [h.2] at hy
        exact .mp hx hy⟩
    else none
  | .nextMono c a b child => do
    let x ← check base child
    if h : x.val = imp a b then
      return ⟨imp (.next c a) (.next c b), by
        have hx := x.property
        rw [h] at hx
        exact .nextMono (members c) hx⟩
    else none
  | .necessitate child => do
    let x ← check base child
    return ⟨allStates x.val, by
      simpa only [allStates, decode, empty_eq, Formula.everywhere] using
        Derivable.necessitate x.property⟩

/-- Accept a certificate only when its computed conclusion equals the requested formula. -/
def proves (cert : Certificate k p) (base : Fin p) (goal : InputFormula k p) : Bool :=
  match cert.check base with
  | none => false
  | some x => decide (x.val = goal)

theorem proves_sound (cert : Certificate k p) (base : Fin p) (goal : InputFormula k p)
    (accepted : cert.proves base goal = true) : Derivable base goal.decode := by
  cases h : cert.check base with
  | none => simp [proves, h] at accepted
  | some x =>
    have eq : x.val = goal := by simpa [proves, h] using accepted
    exact eq ▸ x.property

theorem refutation_sound (cert : Certificate k p) (base : Fin p) (f : InputFormula k p)
    (accepted : cert.proves base (.neg f) = true) : ¬ FiniteSatisfiable f.decode :=
  fun sat => sat.consistent base (cert.proves_sound base _ accepted)

private theorem representsCoalition (A : Fin k → Prop) :
    ∃ c : Vector Bool k, members c = A := by
  classical
  refine ⟨Vector.ofFn (fun a => decide (A a)), ?_⟩
  funext a
  simp [members]

private def Realizes (base : Fin p) (φ : Formula (Fin k) (Fin p)) (c : Certificate k p) : Prop :=
  match c.check base with
  | none => False
  | some x => x.val.decode = φ

private theorem read_result {base : Fin p} {φ : Formula (Fin k) (Fin p)} {c : Certificate k p}
    (h : Realizes base φ c) : ∃ x, c.check base = some x ∧ x.val.decode = φ := by
  cases eq : c.check base with
  | none => simp [Realizes, eq] at h
  | some x => exact ⟨x, rfl, by simpa [Realizes, eq] using h⟩

private theorem represents_derivation {base : Fin p} {φ : Formula (Fin k) (Fin p)}
    (d : Derivable base φ) : ∃ c, Realizes base φ c := by
  induction d with
  | taut f valid =>
    obtain ⟨a,rfl⟩ := exists_input f
    exact ⟨.taut a, by simp [Realizes, check, (isTautology_correct a).mpr valid]⟩
  | bottom A =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    exact ⟨.bottom c, rfl⟩
  | top A =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    exact ⟨.top c, rfl⟩
  | grand f =>
    obtain ⟨a,rfl⟩ := exists_input f
    exact ⟨.grand a, by simp [Realizes, check, imp, decode, empty_eq, full_eq, Formula.imp]⟩
  | superadd A B f g disj =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨d,rfl⟩ := representsCoalition B
    obtain ⟨a,rfl⟩ := exists_input f
    obtain ⟨b,rfl⟩ := exists_input g
    have ok : ∀ i : Fin k, c[i.val] = true → d[i.val] = true → False := disj
    exact ⟨.superadd c d a b, by
      simp only [Realizes, check, dif_pos ok, imp, conj, decode, union_eq, Formula.imp, Formula.conj]⟩
  | fpAlways A f =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨a,rfl⟩ := exists_input f
    exact ⟨.fpAlways c a, rfl⟩
  | gfp A f t =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨a,rfl⟩ := exists_input f
    obtain ⟨b,rfl⟩ := exists_input t
    exact ⟨.gfp c a b, by
      simp [Realizes, check, allStates, empty_eq, imp, conj, decode,
        Formula.everywhere, Formula.imp, Formula.conj]⟩
  | fpUntil A f g =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨a,rfl⟩ := exists_input f
    obtain ⟨b,rfl⟩ := exists_input g
    exact ⟨.fpUntil c a b, rfl⟩
  | lfp A f g t =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨a,rfl⟩ := exists_input f
    obtain ⟨b,rfl⟩ := exists_input g
    obtain ⟨u,rfl⟩ := exists_input t
    exact ⟨.lfp c a b u, by
      simp [Realizes, check, allStates, empty_eq, imp, conj, decode,
        Formula.everywhere, Formula.imp, Formula.conj]⟩
  | @mp f g _ _ ih jh =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := jh
    obtain ⟨x,hx,ex⟩ := read_result hc
    obtain ⟨y,hy,ey⟩ := read_result hd
    obtain ⟨b,rfl⟩ := exists_input g
    have matchImp : y.val = imp x.val b := decode_inj (by simpa only [ex, imp, decode, Formula.imp] using ey)
    exact ⟨.mp x.val b c d, by simp [Realizes, check, hx, hy, matchImp]⟩
  | @nextMono A f g _ ih =>
    obtain ⟨c,rfl⟩ := representsCoalition A
    obtain ⟨a,rfl⟩ := exists_input f
    obtain ⟨b,rfl⟩ := exists_input g
    obtain ⟨d,hd⟩ := ih
    obtain ⟨x,hx,ex⟩ := read_result hd
    have matchImp : x.val = imp a b := decode_inj ex
    exact ⟨.nextMono c a b d, by simp [Realizes, check, hx, matchImp, imp, decode, Formula.imp]⟩
  | necessitate _ ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨x,hx,ex⟩ := read_result hc
    exact ⟨.necessitate c, by simp [Realizes, check, hx, allStates, decode, empty_eq, ex, Formula.everywhere]⟩

/-- On explicit finite-signature formulas the checker recognizes exactly the Hilbert theorems
when quantified over finite proof trees. -/
theorem derivable_iff_certificate (base : Fin p) (f : InputFormula k p) :
    Derivable base f.decode ↔ ∃ c : Certificate k p, c.proves base f = true := by
  constructor
  · intro d
    obtain ⟨c,hc⟩ := represents_derivation d
    obtain ⟨x,hx,ex⟩ := read_result hc
    exact ⟨c, by simp [proves, hx, decode_inj ex]⟩
  · rintro ⟨c,hc⟩
    exact c.proves_sound base f hc

/-- Finite completeness converts absence of a finite model to an accepted refutation. -/
theorem unsatisfiable_iff_refutation (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    (¬ FiniteSatisfiable f.decode) ↔ ∃ c : Certificate k p, c.proves base (.neg f) = true := by
  classical
  rw [finiteSatisfiable_iff_consistent players base, ← derivable_iff_certificate]
  exact Classical.not_not

/-- The second premise of modus ponens must prove the indicated implication.
Here the accepted tree refutes the contradiction obtained by negating truth. -/
example :
    let a : InputFormula 1 1 := topF 0
    let goal := InputFormula.neg (.neg a)
    let good := Certificate.mp a goal (.taut a) (.taut (imp a goal))
    let bad := Certificate.mp a goal (.taut a) (.taut a)
    good.proves 0 goal = true ∧ bad.proves 0 goal = false := by decide

/-- The same nonempty coalition cannot be used on both sides of superadditivity. -/
example :
    let a : InputFormula 1 1 := .atom 0
    ((Certificate.superadd #v[true] #v[false] a a).check 0).isSome = true ∧
      ((Certificate.superadd #v[true] #v[true] a a).check 0).isSome = false := by decide

end Certificate
end ATL
