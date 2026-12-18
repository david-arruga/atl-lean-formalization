import ATL.Expressiveness.AMC

/-! Semantics on the full powerset. No continuity or bound on the closure
ordinal is needed for either fixed point. -/
namespace ATL.AMC
variable {Agent Atom S : Type}

abbrev Env (S : Type) := Nat → S → Prop

def push (ρ : Env S) (X : S → Prop) : Env S
  | 0 => X
  | i+1 => ρ i

def least (F : (S → Prop) → S → Prop) (s : S) :=
  ∀ X, (∀ t, F X t → X t) → X s

def greatest (F : (S → Prop) → S → Prop) (s : S) :=
  ∃ X, X s ∧ ∀ t, X t → F X t

variable (M : Model Agent S Atom)

def eval : AMC Agent Atom → Env S → S → Prop
  | .atom p, _, s => M.label s p
  | .negAtom p, _, s => ¬ M.label s p
  | .var i, ρ, s => ρ i s
  | .conj f g, ρ, s => eval f ρ s ∧ eval g ρ s
  | .disj f g, ρ, s => eval f ρ s ∨ eval g ρ s
  | .dia A f, ρ, s => M.cpre A (eval f ρ) s
  | .box A f, ρ, s => ¬ M.cpre A (fun t => ¬ eval f ρ t) s
  | .mu f, ρ, s => least (fun X => eval f (push ρ X)) s
  | .nu f, ρ, s => greatest (fun X => eval f (push ρ X)) s

theorem monotone (f : AMC Agent Atom) {ρ σ : Env S}
    (sub : ∀ i t, ρ i t → σ i t) (s : S) : eval M f ρ s → eval M f σ s := by
  induction f generalizing ρ σ s with
  | atom | negAtom => exact id
  | var i => exact sub i s
  | conj _ _ ih jh => exact And.imp (ih sub s) (jh sub s)
  | disj _ _ ih jh => exact Or.imp (ih sub s) (jh sub s)
  | dia A _ ih => exact M.cpre_mono A (ih sub)
  | box A _ ih => exact fun hn h => hn (M.cpre_mono A (fun t no yes => no (ih sub t yes)) h)
  | mu f ih =>
    intro h X closed
    apply h X
    exact fun t ht => closed t (ih (ρ := push ρ X) (σ := push σ X)
      (by intro i; cases i with | zero => exact fun _ => id | succ i => exact sub i) t ht)
  | nu f ih =>
    rintro ⟨X, hx, post⟩
    exact ⟨X, hx, fun t ht => ih (ρ := push ρ X) (σ := push σ X)
      (by intro i; cases i with | zero => exact fun _ => id | succ i => exact sub i) t (post t ht)⟩

theorem body_mono (f : AMC Agent Atom) (ρ : Env S) {X Y : S → Prop}
    (sub : ∀ t, X t → Y t) : ∀ t, eval M f (push ρ X) t → eval M f (push ρ Y) t :=
  monotone M f (by intro i; cases i with | zero => exact sub | succ => exact fun _ => id)

theorem mu_unfold (f : AMC Agent Atom) (ρ : Env S) (s : S) :
    eval M (.mu f) ρ s ↔ eval M f (push ρ (eval M (.mu f) ρ)) s := by
  have closed (t) (ht : eval M f (push ρ (eval M (.mu f) ρ)) t) : eval M (.mu f) ρ t :=
    fun X hx => hx t (body_mono M f ρ (fun _ hu => hu X hx) t ht)
  exact ⟨fun h => h _ (body_mono M f ρ closed), closed s⟩

theorem nu_unfold (f : AMC Agent Atom) (ρ : Env S) (s : S) :
    eval M (.nu f) ρ s ↔ eval M f (push ρ (eval M (.nu f) ρ)) s := by
  have post (t) (ht : eval M (.nu f) ρ t) : eval M f (push ρ (eval M (.nu f) ρ)) t := by
    obtain ⟨X, hx, inv⟩ := ht
    exact body_mono M f ρ (fun _ hu => ⟨X, hu, inv⟩) t (inv t hx)
  exact ⟨post s, fun h => ⟨_, h, body_mono M f ρ post⟩⟩

theorem scoped_eval (f : AMC Agent Atom) {n : Nat} (ok : f.Scoped n) {ρ σ : Env S}
    (agree : ∀ i, i < n → ρ i = σ i) : eval M f ρ = eval M f σ := by
  induction f generalizing n ρ σ with
  | atom | negAtom => rfl
  | var i => exact agree i ok
  | conj _ _ ih jh | disj _ _ ih jh =>
    funext s
    rw [eval, eval, ih ok.1 agree, jh ok.2 agree]
  | dia _ _ ih | box _ _ ih =>
    funext s
    rw [eval, eval, ih ok agree]
  | mu f ih | nu f ih =>
    have eq (X) : eval M f (push ρ X) = eval M f (push σ X) := by
      apply ih (n := n+1) ok
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact agree i (Nat.lt_of_succ_lt_succ hi)
    funext s
    rw [eval, eval]
    simp only [eq]

theorem closed_eval {f : AMC Agent Atom} (ok : f.Scoped 0) (ρ σ : Env S) :
    eval M f ρ = eval M f σ :=
  scoped_eval M f ok (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

/-- Negation in positive normal form also complements the valuation of
free variables. In the binder cases use the complement of a candidate set. -/
theorem dual_eval (f : AMC Agent Atom) {ρ σ : Env S}
    (opposite : ∀ i t, σ i t ↔ ¬ ρ i t) (s : S) :
    eval M f.dual σ s ↔ ¬ eval M f ρ s := by
  classical
  have dn (P : Prop) : ¬¬ P ↔ P := ⟨Classical.byContradiction, fun h no => no h⟩
  induction f generalizing ρ σ s with
  | atom => rfl
  | negAtom => exact (dn _).symm
  | var i => exact opposite i s
  | conj _ _ ih jh | disj _ _ ih jh =>
    simp only [dual, eval, ih opposite, jh opposite]
    all_goals grind
  | dia A f ih =>
    have eq : (fun t => ¬ eval M f.dual σ t) = eval M f ρ := by
      funext t
      simp only [ih opposite, dn]
    rw [dual, eval, eval, eq]
  | box A f ih =>
    have eq : eval M f.dual σ = fun t => ¬ eval M f ρ t := funext fun t => propext (ih opposite t)
    rw [dual, eval, eval, eq, dn]
  | mu f ih =>
    constructor
    · rintro ⟨Y, hy, post⟩ h
      apply h (fun t => ¬ Y t) _ hy
      intro t ht yt
      exact (ih (ρ := push ρ (fun u => ¬ Y u)) (σ := push σ Y)
        (by intro i; cases i with | zero => exact fun _ => (dn _).symm | succ i => exact opposite i)
        t).mp (post t yt) ht
    · intro no
      let X := eval M (.mu f) ρ
      refine ⟨fun t => ¬ X t, no, ?_⟩
      intro t ht
      apply (ih (ρ := push ρ X) (σ := push σ (fun u => ¬ X u))
        (by intro i; cases i with | zero => exact fun _ => Iff.rfl | succ i => exact opposite i) t).mpr
      exact fun yes => ht ((mu_unfold M f ρ t).mpr yes)
  | nu f ih =>
    constructor
    · rintro h ⟨X, hx, post⟩
      apply h (fun t => ¬ X t) _ hx
      intro t ht xt
      exact (ih (ρ := push ρ X) (σ := push σ (fun u => ¬ X u))
        (by intro i; cases i with | zero => exact fun _ => Iff.rfl | succ i => exact opposite i)
        t).mp ht (post t xt)
    · intro no Y closed
      apply Classical.byContradiction
      intro ny
      refine no ⟨fun t => ¬ Y t, ny, ?_⟩
      intro t ht
      apply Classical.byContradiction
      intro miss
      exact ht (closed t ((ih (ρ := push ρ (fun u => ¬ Y u)) (σ := push σ Y)
        (by intro i; cases i with | zero => exact fun _ => (dn _).symm | succ i => exact opposite i)
        t).mpr miss))

end ATL.AMC
