import ATL.Satisfiability.Support

/-! SAT-026. Variables are the outer block and one variable per player.
The mask selects the universal variables. The last existential
block extends their valuation on exactly those coordinates. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
abbrev Form (n k : Nat) := Formula (Fin k) (Fin (n+k))

def propOnly {A P : Type} : Formula A P → Prop
  | .atom _ => True
  | .neg f => propOnly f
  | .disj f g => propOnly f ∧ propOnly g
  | _ => False

def nextOnly {A P : Type} : Formula A P → Prop
  | .atom _ => True
  | .neg f => nextOnly f
  | .disj f g => nextOnly f ∧ nextOnly g
  | .next _ f => propOnly f
  | _ => False

def eval {A P : Type} (v : P → Prop) : Formula A P → Prop
  | .atom i => v i
  | .neg f => ¬eval v f
  | .disj f g => eval v f ∨ eval v g
  | _ => False

theorem propositional {A P : Type} (M : Model A S P) (s : S) (f : Formula A P)
    (h : propOnly f) : M.Satisfies f s ↔ eval (M.label s) f := by
  induction f <;> simp_all [propOnly,Model.Satisfies,eval]

def valuation (x : Fin n → Prop) (z : Fin k → Prop) (i : Fin (n+k)) :=
  if e : i.val < n then x ⟨i.val,e⟩ else z ⟨i.val-n,by omega⟩

def sentence (U : Fin k → Prop) (B : Form n k) :=
  ∃ x : Fin n → Prop, ∀ y : Fin k → Prop, ∃ z : Fin k → Prop,
    (∀ i, U i → (z i ↔ y i)) ∧ eval (valuation x z) B

def outer (k : Nat) (i : Fin n) : Form n k :=
  .disj (.next (fun _ => False) (.atom (i.castAdd k)))
    (.next (fun _ => False) (.neg (.atom (i.castAdd k))))

def own (n : Nat) (i : Fin k) : Form n k :=
  .conj (.next (· = i) (.atom (Fin.natAdd n i)))
    (.next (· = i) (.neg (.atom (Fin.natAdd n i))))

def reduce (U : Fin k → Prop) (B : Form n k) : Form n k :=
  .conj (conjunction B.baseAtom ((List.finRange n).map (outer k)))
    (.conj (conjunction B.baseAtom ((List.finRange k).map (own n))) (.neg (.next U (.neg B))))

theorem allNext (a : Fin (n+k)) (xs : List (Form n k)) (h : ∀ f ∈ xs, nextOnly f) :
    nextOnly (conjunction a xs) := by
  induction xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons f xs ih => exact ⟨h f (by simp),ih fun g e => h g (by simp [e])⟩

theorem flat (U : Fin k → Prop) (B : Form n k) (b : propOnly B) : nextOnly (reduce U B) := by
  refine ⟨allNext _ _ ?_,allNext _ _ ?_,b⟩
  · simp [outer,nextOnly,propOnly]
  · simp [own,conj,nextOnly,propOnly]

theorem mentions (a : Fin (n+k)) (xs : List (Form n k)) {f : Form n k} (h : f ∈ xs)
    {i : Fin k} (e : f.support i) : (conjunction a xs).support i := by
  induction xs with
  | nil => contradiction
  | cons g xs ih =>
    rcases List.mem_cons.mp h with rfl | d
    · exact Or.inl e
    · exact Or.inr (ih d)

theorem supportAll (U : Fin k → Prop) (B : Form n k) (i : Fin k) : (reduce U B).support i :=
  Or.inr (Or.inl (mentions _ _ (f:=own n i) (by simp) (Or.inl (Or.inl rfl))))

theorem tight (z : 0 < k) (U : Fin k → Prop) (B : Form n k) :
    (reduce U B).TightSatisfiable ↔ FiniteSatisfiable (reduce U B) := by
  have t : ¬(reduce U B).HasOutsider id := by
    rintro ⟨i,g⟩
    exact g i (supportAll U B i) rfl
  simpa only [renamePlayers_id] using tight_iff (i:=id) z (fun _ _ _ _ h => h) t

end ATL.Flat
