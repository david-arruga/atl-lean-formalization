import ATL.Complexity.ATSPrintIndexPrefix

/-! Running a child under a saved prefix does not change the child
trace. The spare stack can hold any finite list of label bits. -/
namespace ATL.Complexity.ATSPrintIndex.Prefix
open Encoding ATSStack Frame

variable {C A : Type} [DecidableEq A]

abbrev Full (C A : Type) := State (Control C) (Track A) Bool

def embed (s : Word) (x : State C A Bool) : Full C A :=
  ⟨.call x.control,pair x.stacks s⟩

def inside (x : Full C A) := fun k => x.stacks (.inl k)

omit [DecidableEq A] in
theorem ext {x y : Full C A} (a : x.control = y.control) (b : inside x = inside y)
    (s : x.stacks (.inr ()) = y.stacks (.inr ())) : x = y := by
  have eq : x.stacks = y.stacks := by
    funext j
    cases j with
    | inl k => exact congrFun b k
    | inr i => exact s
  cases x; cases y
  exact State.mk.injEq .. |>.mpr ⟨a,eq⟩

variable (P : Program C A Bool) (R : Ports A) (B : Stacks A Bool)

theorem lift_step (s : Word) (x : State C A Bool) (live : P.answer x.control = none) :
    (adapt P R).tick (embed s x) = embed s (P.tick x) := by
  dsimp only [adapt,Program.tick,embed,instruction]
  rw [live]
  exact ext rfl rfl rfl

theorem lift_path (s : Word) {x y : State C A Bool} {n : Nat} (h : P.Path x n y) :
    (adapt P R).Path (embed s x) n (embed s y) := by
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
    | none => exact ((Program.Path.step (lift_step P R s x a)).trans (ih e)).mono (by omega)
    | some b =>
      rw [show P.tick x = x by rw [Program.tick,a]] at e
      exact (ih e).mono (by omega)

def atBody (m : Control C) (w t s : Word) : Full C A := ⟨m,pair (R.load B w t) s⟩

theorem load_layer (w t : Word) :
    (layer R).load (pair B []) w t = pair (R.load B w t) [] := by
  funext j
  cases j <;> simp [layer,Ports.load,pair]

theorem edit_both (a b : Op Bool) (w t : Word) :
    edit (both R a b) (R.load B w t) = R.load B (a.act w) (b.act t) := by
  funext k
  by_cases h : k = R.src
  · subst k
    simp [edit,both,Ports.load]
  · by_cases j : k = R.dst
    · simp [edit,both,changeAt,Ports.load,j,Ne.symm R.ne]
    · simp [edit,both,changeAt,Ports.load,h,j,Op.act]

end ATL.Complexity.ATSPrintIndex.Prefix
