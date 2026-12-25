import ATL.Satisfiability.HintikkaState

/-! A boundary of the literal two-stage closure. This concerns a size
argument about possible states, not the soundness of the expansion rule.
The sole agent occurs in the input, so the signature is tight. -/
namespace ATL.Hintikka.Boundary
open Form

abbrev T := Form Unit Unit
def a : T := atom ()
def u : T := «until» (fun _ => True) a a
def seed : T := imp u a
def step : T := next (fun _ => True) u
def first := conj (neg a) (neg a)
def second := conj (neg a) (neg step)

def pool : Pool Unit Unit :=
  [seed,u,a,conj a step,imp a (neg step),neg step,step]

theorem cl_subset {f : T} (h : Cl seed f) : f ∈ pool := by
  induction h with
  | root => exact List.mem_cons_self
  | step _ e ih =>
    simp [pool] at ih
    rcases ih with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [pool,seed,u,a,Boundary.step,conj,children,extra] at e ⊢ <;> grind

theorem absent : ¬ Ecl seed () first ∧ ¬ Ecl seed () second := by
  have aux (f : T) (h : Ecl seed () f) :
      f ∈ pool ∨ (∃ g ∈ pool, f = neg g) ∨ (∃ g, f = dual g) ∨
        f = top () ∨ f = serial () := by
    rcases h with c|⟨g,b,rfl⟩|⟨g,_,rfl⟩|rfl|rfl
    · exact .inl (cl_subset c)
    · exact .inr (.inl ⟨g,cl_subset b,rfl⟩)
    · exact .inr (.inr (.inl ⟨g,rfl⟩))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  constructor <;> intro h <;> have b := aux _ h <;>
    simp [pool,first,second,dual,top,serial,seed,u,a,step,conj] at b <;> grind

theorem introduced : Ecl seed () (neg u) :=
  .inr (.inl ⟨u,.step .root (by simp [children,seed]),rfl⟩)

theorem no_closed {D : T → Prop} (d : Closed D) (n : D (neg u)) :
    ¬ Sub D (Ecl seed ()) := by
  intro sub
  rcases d.block _ _ _ n with h|h
  · exact absent.1 (sub _ h)
  · exact absent.2 (sub _ h)

def start (f : T) := f = seed
def branch (f : T) :=
  f = seed ∨ f = neg u ∨ f = first ∨ f = neg a ∨ f = neg (neg (neg a))

theorem minimal : Minimal start branch := by
  refine ⟨fun _ h => .inl h,?_,?_⟩
  · constructor <;> simp only [branch,first,seed,u,a,conj] <;> grind
  · intro R incl closed sub
    have root : R seed := incl _ rfl
    have noAtom : ¬ R a := by
      intro h
      have := sub _ h
      simp [branch,seed,a,u,first,conj] at this
    have n : R (neg u) := (closed.imply u a root).resolve_right noAtom
    have one : R first := (closed.block _ _ _ n).resolve_right (by
      intro h
      have := sub _ h
      simp [branch,seed,a,u,first,conj] at this)
    have b := closed.refute _ _ one
    rintro f (rfl|rfl|rfl|rfl|rfl)
    · exact root
    · exact n
    · exact one
    · exact b.1
    · exact b.2

theorem state_outside : ∃ D, SR () start D ∧ ¬ Sub D (Ecl seed ()) := by
  have sr : SR () start (finish () branch) := ⟨branch,minimal,rfl⟩
  exact ⟨_,sr,no_closed (sr_closed sr) (.inl (.inr (.inl rfl)))⟩

end ATL.Hintikka.Boundary
