import ATL.Model.ATSPredecessor
import ATL.Model.Bisimulation

/-! MC-011. The eight patterns of a three-literal clause in
LMO08, Proposition 3.8. Store the assignment bits instead of
the signs of the uniquely falsified signed clause. This complements
each of the three signs. Repeated variables, including opposite
occurrences, require no promise. -/
namespace ATL.Complexity.ATSClauses
variable {m n : Nat}

abbrev Clause (m : Nat) := Fin 3 → Fin m × Bool
abbrev Pattern := Fin 3 → Bool
abbrev Player (m : Nat) := Option (Fin m)
abbrev State (n : Nat) := Option (Fin n × Pattern)

structure Instance (m n : Nat) where
  clause : Fin n → Clause m
  positive : 0 < n

variable (x : Instance m n)

def matchesSign (c : Clause m) (b : Pattern) := ∃ i, b i = (c i).2

def values (v : Fin m → Bool) (j : Fin n) : Pattern := fun i => v (x.clause j i).1

def Satisfiable := ∃ v, ∀ j, matchesSign (x.clause j) (values x v j)

def coalition : Player m → Prop
  | none => False
  | some _ => True

/-- At the root the challenger picks a clause. Each variable player
picks one Boolean value for all its occurrences. -/
def Action (n : Nat) : Player m → Type
  | none => Fin n
  | some _ => Bool

def permits : (a : Player m) → Action n a → State n → Prop
  | _,_,none => False
  | none,j,some (l,_) => l = j
  | some a,v,some (l,b) => ∀ i, (x.clause l i).1 = a → b i = v

def destination (j : ∀ a : Player m, Action n a) : State n :=
  some (j none,values x (fun a => j (some a)) (j none))

theorem singleton (j : ∀ a : Player m, Action n a) (t : State n) :
    (∀ a, permits x a (j a) t) ↔ t = destination x j := by
  constructor
  · intro h
    cases t with
    | none => exact False.elim (h none)
    | some t =>
      obtain ⟨l,b⟩ := t
      have e : l = j none := h none
      subst l
      have u : b = values x (fun a => j (some a)) (j none) :=
        funext fun i => h (some (x.clause (j none) i).1) i rfl
      exact congrArg (fun z => some (j none,z)) u
  · rintro rfl a
    cases a with
    | none => rfl
    | some a =>
      intro i e
      exact congrArg (fun b => (j (some b) : Bool)) e

def marked : State n → Prop
  | none => False
  | some (l,b) => matchesSign (x.clause l) b

/-- At a non-root location all indices describe the singleton
self-loop proposal. The use of repeated indices has no effect on
the represented sets or on the semantic theorem. -/
def system : IndexedATS (Player m) (State n) (Fin 1) where
  Choice _ a := Action n a
  available _ a := by
    cases a with
    | none => exact ⟨⟨0,x.positive⟩⟩
    | some _ => exact ⟨false⟩
  allows s a v t := match s with
    | none => permits x a v t
    | some z => t = some z
  resolve s j := match s with
    | none => destination x j
    | some z => some z
  singleton s j t := by
    cases s with
    | none => exact singleton x j t
    | some _ => exact ⟨fun h => h none,fun h _ => h⟩
  label s _ := marked x s

def play (v : Fin m → Bool) (l : Fin n) : ∀ a : Player m, Action n a
  | none => l
  | some a => v a

theorem predecessor :
    (system x).toModel.cpre coalition (marked x) none ↔ Satisfiable x := by
  constructor
  · rintro ⟨p,h⟩
    let v := fun i : Fin m => (p (some i) trivial : Bool)
    refine ⟨v,fun l => h (play v l) ?_⟩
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
    change matchesSign (x.clause (j none)) (values x (fun a => j (some a)) (j none))
    rw [u]
    exact h _

theorem next :
    (system x).toModel.Satisfies (.next coalition (.atom 0)) none ↔ Satisfiable x :=
  (Model.satisfies_next_iff_cpre ..).trans (predecessor x)

end ATL.Complexity.ATSClauses
