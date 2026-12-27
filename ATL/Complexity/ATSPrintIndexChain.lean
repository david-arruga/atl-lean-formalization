import ATL.Complexity.ATSPrintIndexJoin

/-! Composition of two prepared stack banks. In the first phase
the right input is inert. In the second the left input is inert.
The common output is never scanned during transfer. -/
namespace ATL.Complexity.ATSPrintIndex.Join
open Encoding ATSStack

variable {C D A B : Type} [DecidableEq A] [DecidableEq B]
  {P : Program C A Bool} {T : Program D B Bool} {a : A} {b : B}
  {s : Stacks A Bool} {v : Stacks B Bool} {w u : Word} {m n : Nat}

theorem left_path (T : Program D B Bool) (a : A) (b : B) (v : Stacks B Bool)
    {x y : State C A Bool} (h : P.Path x n y) :
    (chain P T a b).Path (left a b v x) n (left a b v y) := by
  obtain ⟨i,l,e⟩ := h
  apply Program.Path.mono _ l
  clear l
  induction i generalizing x with
  | zero =>
    change x = y at e
    subst x
    exact .refl _
  | succ i ih =>
    rw [Program.runFrom_step] at e
    cases t : P.answer x.control with
    | none => exact ((Program.Path.step (left_step P T a b v x t)).trans (ih e)).mono (by omega)
    | some c =>
      rw [show P.tick x = x by rw [Program.tick,t]] at e
      exact (ih e).mono (by omega)

theorem right_path (P : Program C A Bool) (a : A) (b : B) (s : Stacks A Bool)
    {x y : State D B Bool} (h : T.Path x n y) :
    (chain P T a b).Path (right a s x) n (right a s y) := by
  obtain ⟨i,l,e⟩ := h
  apply Program.Path.mono _ l
  clear l
  induction i generalizing x with
  | zero =>
    change x = y at e
    subst x
    exact .refl _
  | succ i ih =>
    rw [Program.runFrom_step] at e
    exact ((Program.Path.step (right_step P T a b s x)).trans (ih e)).mono (by omega)

theorem Push.trans (h : Push P a s w n) (g : Push T b v u m) :
    Push (chain P T a b) (.inr b) (banks a s v) (u ++ w) (n+1+m) := by
  intro t
  obtain ⟨q,f,j⟩ := h t
  obtain ⟨r,k,l⟩ := g (w ++ t)
  have x := left_path T a b v j
  have y := right_path P a b s l
  rw [banks_left,banks_left] at x
  rw [banks_right,banks_right] at y
  have p : ∀ z, (chain P T a b).Path ⟨.inl q,z⟩ 1 ⟨.inr T.start,z⟩ := by
    intro z
    apply Program.Path.step
    dsimp only [Program.tick,chain,command]
    rw [f]
    rfl
  rw [List.append_assoc]
  exact ⟨.inr r,k,(x.trans (p _)).trans y⟩

theorem Push.mono (h : Push P a s w n) (l : n ≤ m) : Push P a s w m := by
  intro t
  obtain ⟨q,f,j⟩ := h t
  exact ⟨q,f,j.mono l⟩

end ATL.Complexity.ATSPrintIndex.Join
