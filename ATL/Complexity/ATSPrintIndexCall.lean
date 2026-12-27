import ATL.Complexity.ATSPrintIndexFrame

/-! Child paths lift to the list program without changing any frame
stack. If the child halts early, discard all of its frozen steps. -/
namespace ATL.Complexity.ATSPrintIndex.Frame
open Encoding ATSStack

variable {Q K : Type} [DecidableEq K]

abbrev Full (Q K : Type) := State (Mode Q) (Track K) Bool

def outer (m : Mode Q) (b : Stacks K Bool) (s p c : Word) : Full Q K :=
  ⟨m,extras b s p c⟩

def embed (s p c : Word) (x : State Q K Bool) : Full Q K :=
  outer (.call x.control) x.stacks s p c

def inside (x : Full Q K) := fun k => x.stacks (.inl k)

omit [DecidableEq K] in
theorem ext {x y : Full Q K} (a : x.control = y.control) (b : inside x = inside y)
    (s : x.stacks (.inr 0) = y.stacks (.inr 0))
    (p : x.stacks (.inr 1) = y.stacks (.inr 1))
    (c : x.stacks (.inr 2) = y.stacks (.inr 2)) : x = y := by
  have eq : x.stacks = y.stacks := by
    funext j
    cases j with
    | inl k => exact congrFun b k
    | inr i =>
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact s
      · exact p
      · exact c
  cases x; cases y
  exact State.mk.injEq .. |>.mpr ⟨a,eq⟩

variable (P : Program Q K Bool) (R : Ports K) (B : Stacks K Bool)

theorem lift_step (s p c : Word) (x : State Q K Bool) (live : P.answer x.control = none) :
    (wrap P R).tick (embed s p c x) = embed s p c (P.tick x) := by
  dsimp only [wrap,Program.tick,embed,outer,instruction]
  rw [live]
  exact ext rfl rfl rfl rfl rfl

theorem lift_path (s p c : Word) {x y : State Q K Bool} {n : Nat} (h : P.Path x n y) :
    (wrap P R).Path (embed s p c x) n (embed s p c y) := by
  obtain ⟨t,le,e⟩ := h
  apply Program.Path.mono _ le
  clear le
  induction t generalizing x with
  | zero =>
    change x = y at e
    subst x
    exact .refl _
  | succ t ih =>
    rw [Program.runFrom_step] at e
    cases a : P.answer x.control with
    | none =>
      exact ((Program.Path.step (lift_step P R s p c x a)).trans (ih e)).mono (by omega)
    | some b =>
      rw [show P.tick x = x by rw [Program.tick,a]] at e
      exact (ih e).mono (by omega)

def atBody (m : Mode Q) (s p c w t : Word) : Full Q K :=
  outer m (R.load B w t) s p c

theorem load_up (s t : Word) :
    R.up.load (R.base B) s t = extras (R.load B [] t) s [] [] := by
  funext j
  cases j with
  | inl k =>
    by_cases h : k = R.dst
    · subst k
      simp [Ports.up,Ports.load,extras,Ne.symm R.ne]
    · simp [Ports.up,Ports.load,Ports.base,extras,h]
  | inr i =>
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [Ports.up,Ports.load,Ports.base,extras]

theorem edit_src (op : Op Bool) (w t : Word) :
    edit (changeAt R.src op) (R.load B w t) = R.load B (op.act w) t := by
  funext k
  by_cases h : k = R.src <;> simp [edit,changeAt,Ports.load,h,Op.act]

theorem edit_dst (op : Op Bool) (w t : Word) :
    edit (changeAt R.dst op) (R.load B w t) = R.load B w (op.act t) := by
  funext k
  by_cases h : k = R.dst
  · subst k
    simp [edit,changeAt,Ports.load,Ne.symm R.ne]
  · simp [edit,changeAt,Ports.load,h,Op.act]

end ATL.Complexity.ATSPrintIndex.Frame
