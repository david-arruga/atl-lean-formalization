import ATL.Complexity.ATSCheckedTreeStep

/-! Inspect every prefix with an independent budget. After a
complete tree, the source must be empty. Any malformed boundary
before that point is reached through a valid prefix. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack
variable {k p : Nat}

def localOK (k p : Nat) (w slots : Word) : Prop :=
  if slots = [] then w = [] else ∃ d r, Token k p w d r

def observe (k p n s : Nat) (w : Word) (t : Nat) : Prop :=
  let y := scanner.runFrom (entry k p n s w) t
  localOK k p (y.stacks .src) (y.stacks .slots)

theorem halt {n s t : Nat} {w : Word} (h : n = 0 ∨ s = 0) (l : 1 ≤ t) :
    observe k p n s w t ↔ localOK k p w (ATSPrintIndex.unary s) := by
  have a : scanner.Path (entry k p n s w) 1 (pos .done w n s k (indexWidth p) 0) := by
    rcases h with rfl | rfl
    · exact .step rfl
    · cases n <;> exact .step rfl
  unfold observe
  rw [scanner.stable a (b:=true) rfl l]
  rfl

theorem shift {w r : Word} {d : Nat} (h : Token k p w d r)
    {t : Nat} (l : 2*w.length+1 ≤ t) (n s : Nat) :
    ∃ b, 2*r.length+1 ≤ b ∧ (observe k p (n+1) (s+1) w t ↔ observe k p n (s+d) r b) := by
  obtain ⟨i,u,e⟩ := h.step n s
  refine ⟨t-i,by omega,?_⟩
  unfold observe
  conv => lhs; rw [show t = i+(t-i) by omega,Program.runFrom_add,e]

theorem complete {s : Nat} {w : Word} (h : Forest k p s w)
    (n t : Nat) (l : 2*w.length+1 ≤ t) : observe k p n s w t := by
  induction n generalizing w s t with
  | zero =>
    rw [halt (.inl rfl) (by omega)]
    cases s with
    | zero => exact (empty _).mp h
    | succ s =>
      obtain ⟨d,r,a,_⟩ := peel h
      exact ⟨d,r,a⟩
  | succ n ih =>
    cases s with
    | zero =>
      rw [halt (.inr rfl) (by omega)]
      exact (empty _).mp h
    | succ s =>
      obtain ⟨d,r,a,g⟩ := peel h
      obtain ⟨b,u,e⟩ := shift a l n s
      exact e.mpr (ih g b u)

theorem sound (m : Nat) (w : Word) (s : Nat) (l : w.length ≤ m)
    (h : ∀ i ≤ m, ∃ t, 2*w.length+1 ≤ t ∧ observe k p i s w t) : Forest k p s w := by
  induction m generalizing w s with
  | _ =>
    obtain ⟨t,u,v⟩ := h 0 (Nat.zero_le _)
    rw [halt (.inl rfl) (by omega)] at v
    cases s with
    | zero => exact (empty _).mpr v
    | succ s =>
      have a : ∃ d r, Token k p w d r := v
      obtain ⟨d,r,e⟩ := a
      have g := e.short
      first
      | omega
      | rename_i m ih
        apply rebuild e
        apply ih _ _ (by omega)
        intro i j
        obtain ⟨t',u',v'⟩ := h (i+1) (by omega)
        obtain ⟨b,o,f⟩ := shift e u' i s
        exact ⟨b,o,f.mp v'⟩

theorem iff_tree (k p : Nat) (w : Word) :
    (∃ f : InputFormula k p, w = putTree f []) ↔
      ∀ i : Fin (w.length+1), observe k p i.val 1 w (2*w.length+1) := by
  rw [← single]
  exact ⟨fun h i => complete h _ _ (Nat.le_refl _),fun h =>
    sound w.length w 1 (Nat.le_refl _) (fun i l => ⟨_,Nat.le_refl _,h ⟨i,by omega⟩⟩)⟩

end ATL.Complexity.ATSPromise.Syntax
