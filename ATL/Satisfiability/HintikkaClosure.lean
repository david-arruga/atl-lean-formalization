import ATL.Satisfiability.HintikkaTruth

/-! A finite vocabulary closed under each label requirement of GS09
Definition 3.2. This is a sufficient vocabulary, not a minimality claim
about Definitions 4.4–4.5. In particular both signs of a temporal formula
are handled even when a sign is introduced by an implication. -/
namespace ATL.Hintikka
open Form
variable {A P S : Type}
abbrev Pool (A P : Type) := List (Form A P)
def dual (f : Form A P) := next (fun _ => False) (neg f)

def negative : Form A P → Pool A P
  | atom _ => []
  | neg f => [f]
  | imp f g => [f, neg g]
  | next _ f => [neg f, dual f]
  | always C f => [neg f, neg (next C (always C f))]
  | «until» C f g => [conj (neg g) (neg f), conj (neg g) (neg (next C («until» C f g)))]

def needs : Form A P → Pool A P
  | atom _ => []
  | neg f => negative f
  | imp f g => [neg f,g]
  | next _ f => [f]
  | always C f => [f,next C (always C f)]
  | «until» C f g => [f,g,conj f (next C («until» C f g))]

def Enough (D : Form A P → Prop) := ∀ f, D f → ∀ g ∈ needs f, D g

def closedList (l : Pool A P) := Enough (· ∈ l)

def pair (f : Form A P) := [f,neg f]

def stepPool (C : A → Prop) (f : Form A P) :=
  [next C f,neg (next C f),dual f]

def joinPool (f g : Form A P) := [conj f g,neg (neg g)]

def kit : Form A P → Pool A P
  | atom p => pair (atom p)
  | neg f => pair (neg f) ++ kit f
  | imp f g => pair (imp f g) ++ kit f ++ kit g
  | next C f => stepPool C f ++ kit f
  | always C f => pair (always C f) ++ stepPool C (always C f) ++ kit f
  | «until» C f g =>
    let u := «until» C f g
    pair u ++ stepPool C u ++ joinPool f (next C u) ++
      joinPool (neg g) (neg f) ++ joinPool (neg g) (neg (next C u)) ++ kit f ++ kit g

theorem signs (f : Form A P) : f ∈ kit f ∧ neg f ∈ kit f := by
  cases f <;> simp only [kit,pair,stepPool,List.mem_append,List.mem_cons] <;> simp

theorem sufficient (f : Form A P) : closedList (kit f) := by
  induction f with
  | atom a => simp [closedList,Enough,kit,pair,needs,negative]
  | neg f ih =>
    rw [kit]
    intro u m v h
    rcases List.mem_append.mp m with a|a
    · simp [pair] at a
      rcases a with rfl|rfl
      · exact List.mem_append_right _ (ih _ (signs f).2 _ h)
      · simp [needs,negative] at h; subst v; exact List.mem_append_right _ (signs f).1
    · exact List.mem_append_right _ (ih u a v h)
  | imp f g ih jh =>
    rw [kit]
    intro u m v h
    simp only [List.mem_append] at m ⊢
    rcases m with (a|a)|a
    · simp [pair] at a
      rcases a with rfl|rfl <;> simp [needs,negative] at h <;>
        grind [signs]
    · exact .inl (.inr (ih u a v h))
    · exact .inr (jh u a v h)
  | next C f ih =>
    rw [kit]
    intro u m v h
    simp only [List.mem_append] at m ⊢
    rcases m with a|a
    · simp [stepPool] at a ⊢
      rcases a with rfl|rfl|rfl <;> simp [needs,negative,dual] at h ⊢ <;> grind [signs]
    · exact .inr (ih u a v h)
  | always C f ih =>
    rw [kit]
    intro u m v h
    simp only [List.mem_append] at m ⊢
    rcases m with a|a
    · simp [pair,stepPool] at a ⊢
      rcases a with (rfl|rfl)|rfl|rfl|rfl <;> simp [needs,negative,dual] at h ⊢ <;> grind [signs]
    · exact .inr (ih u a v h)
  | «until» C f g ih jh =>
    rw [kit]
    intro u m v h
    simp only [List.mem_append] at m ⊢
    rcases m with (a|a)|a
    · simp only [pair,stepPool,joinPool,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
      rcases a with ((((rfl|rfl)|(rfl|rfl|rfl))|(rfl|rfl))|(rfl|rfl))|(rfl|rfl) <;>
        simp only [needs,negative,dual,conj,List.mem_cons,List.not_mem_nil,or_false] at h ⊢ <;>
        grind [signs]
    · exact .inl (.inr (ih u a v h))
    · exact .inr (jh u a v h)

end ATL.Hintikka
