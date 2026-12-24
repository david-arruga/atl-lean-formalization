import ATL.Model.Transfer

/-! A product construction for GS09, Definition 6.2, on uniform menus. The state space is a full
Cartesian product. Only the current global state and one action enter
each coordinate. The extra marker permits a copy of every old state. -/
namespace ATL.Model.Moore
variable {Agent S Act Atom : Type}

/-- Local memory holds a previous state with an optional own action. -/
abbrev Memory (S Act : Type) := S × Option Act
abbrev Product (Agent S Act : Type) := Agent → Memory S Act

variable (a₀ : Agent) (fallback : Act) (δ : S → (Agent → Act) → S)

def initial (s : S) : Product Agent S Act := fun _ => (s, none)

/-- The distinguished coordinate supplies the previous state. This also
gives a total interpretation on inconsistent, unreachable tuples. -/
def read (x : Product Agent S Act) : S :=
  match (x a₀).2 with
  | none => (x a₀).1
  | some _ => δ (x a₀).1 (fun a => (x a).2.getD fallback)

def localStep (x : Product Agent S Act) (u : Act) : Memory S Act :=
  (read a₀ fallback δ x, some u)

def update (x : Product Agent S Act) (j : Agent → Act) : Product Agent S Act :=
  fun a => localStep a₀ fallback δ x (j a)

/-- Local control with arbitrary changes to simultaneous actions by other agents. -/
theorem own (x : Product Agent S Act) {j k : Agent → Act} {a : Agent} (h : j a = k a) :
    update a₀ fallback δ x j a = update a₀ fallback δ x k a :=
  congrArg (localStep a₀ fallback δ x) h

theorem sectionLaw (s : S) : read a₀ fallback δ (initial s) = s := rfl

theorem commute (x : Product Agent S Act) (j : Agent → Act) :
    read a₀ fallback δ (update a₀ fallback δ x j) = δ (read a₀ fallback δ x) j := rfl

/-- The projection preserves full ATL truth even away from the initial copies. -/
theorem truth (V : S → Atom → Prop) (x : Product Agent S Act) (f : Formula Agent Atom) :
    (ofTransition ⟨fallback⟩ δ V).Satisfies f (read a₀ fallback δ x) ↔
      (ofTransition ⟨fallback⟩ (update a₀ fallback δ) (V ∘ read a₀ fallback δ)).Satisfies f x := by
  apply satisfies_of_transition_relation ⟨fallback⟩ (fun s y => s = read a₀ fallback δ y) _ _ f rfl
  · rintro _ y rfl j
    exact (commute a₀ fallback δ y j).symm
  · rintro _ y rfl p
    rfl

end ATL.Model.Moore
