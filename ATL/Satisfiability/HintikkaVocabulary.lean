import ATL.Satisfiability.HintikkaFinite

/-! GS09 Definitions 4.4–4.5 on a tight signature. Distinguish the
literal two-stage closure from a vocabulary closed under the rules.
Use the tautology p → p for the derived constant in Section 2.1. -/
namespace ATL.Hintikka
open Form
variable {A P : Type}

def top (p : P) : Form A P := imp (atom p) (atom p)
def serial (p : P) : Form A P := next (fun _ => True) (top p)

def children : Form A P → Pool A P
  | atom _ => []
  | neg f | next _ f | always _ f => [f]
  | imp f g | «until» _ f g => [f,g]

def extra : Form A P → Pool A P
  | «until» C f g => [conj f (next C («until» C f g))]
  | neg («until» C f g) =>
    [conj (neg g) (neg f),conj (neg g) (neg (next C («until» C f g)))]
  | always C f => [conj f (next C (always C f))]
  | _ => []

inductive Cl (f : Form A P) : Form A P → Prop where
  | root : Cl f f
  | step {u v} (h : Cl f u) (e : v ∈ children u ++ extra u) : Cl f v

def Ecl (f : Form A P) (p : P) (v : Form A P) : Prop :=
  Cl f v ∨ (∃ u, Cl f u ∧ v = neg u) ∨
    (∃ u, Cl f (neg (next (fun _ => True) u)) ∧ v = dual u) ∨ v = top p ∨ v = serial p

/-- Auxiliary bound for the literal closure. A negated until generates
two conjunctions. Under our abbreviation each contributes its inner
implication and its doubly negated right operand as subformulas. -/
def both (f g : Form A P) : Pool A P :=
  [conj f g,imp f (neg g),neg g]

def unfolding (C : A → Prop) (u f : Form A P) :=
  [next C u] ++ both f (next C u)

def envelope : Form A P → Pool A P
  | atom p => pair (atom p)
  | neg f => pair (neg f) ++ envelope f
  | imp f g => pair (imp f g) ++ envelope f ++ envelope g
  | next C f => pair (next C f) ++ envelope f
  | always C f => pair (always C f) ++ unfolding C (always C f) f ++ envelope f
  | «until» C f g =>
    let u := «until» C f g
    pair u ++ unfolding C u f ++ both (neg g) (neg f) ++
      both (neg g) (neg (next C u)) ++ envelope f ++ envelope g

theorem inside (f : Form A P) : f ∈ envelope f ∧ neg f ∈ envelope f := by
  cases f <;> simp [envelope,pair]

theorem envelope_size (f : Form A P) : (envelope f).length ≤ 12 * size f := by
  induction f <;> simp only [envelope,pair,size,unfolding,both,List.length_cons,
    List.length_append,List.length_nil] <;> omega

theorem envelope_closed (f : Form A P) :
    ∀ u ∈ envelope f, ∀ v ∈ children u ++ extra u, v ∈ envelope f := by
  induction f with
  | atom p => simp [envelope,pair,children,extra]
  | neg f ih =>
    rw [envelope]
    intro u a v h
    simp only [List.mem_append] at a ⊢
    rcases a with a|a
    · simp [pair] at a
      rcases a with rfl|rfl
      · exact .inr (ih _ (inside f).2 v h)
      · simp [children,extra] at h; subst v; exact .inr (inside _).2
    · exact .inr (ih u a v h)
  | imp f g ih jh =>
    rw [envelope]
    intro u a v h
    simp only [List.mem_append] at a ⊢
    rcases a with (a|a)|a
    · simp [pair] at a ⊢
      rcases a with rfl|rfl <;> simp [children,extra] at h <;> grind [inside]
    · exact .inl (.inr (ih u a v h))
    · exact .inr (jh u a v h)
  | next C f ih =>
    rw [envelope]
    intro u a v h
    simp only [List.mem_append] at a ⊢
    rcases a with a|a
    · simp [pair] at a ⊢
      rcases a with rfl|rfl <;> simp [children,extra] at h <;> grind [inside]
    · exact .inr (ih u a v h)
  | always C f ih =>
    rw [envelope]
    intro u a v h
    simp only [List.mem_append] at a ⊢
    rcases a with a|a
    · simp [pair,unfolding,both] at a ⊢
      rcases a with (rfl|rfl)|rfl|rfl|rfl|rfl <;>
        simp [children,extra,conj] at h ⊢ <;> grind [inside]
    · exact .inr (ih u a v h)
  | «until» C f g ih jh =>
    rw [envelope]
    intro u a v h
    simp only [List.mem_append] at a ⊢
    rcases a with (a|a)|a
    · simp only [pair,unfolding,both,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
      rcases a with (((rfl|rfl)|(rfl|rfl|rfl|rfl))|(rfl|rfl|rfl))|(rfl|rfl|rfl) <;>
        simp only [children,extra,conj,List.mem_cons,List.mem_append,List.not_mem_nil,
          or_false] at h ⊢ <;> grind [inside]
    · exact .inl (.inr (ih u a v h))
    · exact .inr (jh u a v h)

theorem covered {f g : Form A P} (h : Cl f g) : g ∈ envelope f := by
  induction h with
  | root => exact (inside _).1
  | step _ e ih => exact envelope_closed _ _ ih _ e

def extendedList (f : Form A P) (p : P) :=
  top p :: serial p :: (envelope f ++ (envelope f).map neg ++ (envelope f).map dual)

theorem extended_size (f : Form A P) (p : P) :
    (extendedList f p).length ≤ 36 * size f + 2 := by
  have := envelope_size f
  simp only [extendedList,List.length_cons,List.length_append,List.length_map]
  omega

theorem extended_covered {f g : Form A P} {p : P} (h : Ecl f p g) :
    g ∈ extendedList f p := by
  simp only [extendedList,List.mem_cons,List.mem_append]
  rcases h with a|⟨u,a,rfl⟩|⟨u,a,rfl⟩|rfl|rfl
  · exact .inr (.inr (.inl (.inl (covered a))))
  · exact .inr (.inr (.inl (.inr (List.mem_map.mpr ⟨_,covered a,rfl⟩))))
  · have b := Cl.step a (v := next (fun _ => True) u) (by simp [children])
    have c := Cl.step b (v := u) (by simp [children,extra])
    exact .inr (.inr (.inr (List.mem_map.mpr ⟨_,covered c,rfl⟩)))
  · exact .inl rfl
  · exact .inr (.inl rfl)

end ATL.Hintikka
