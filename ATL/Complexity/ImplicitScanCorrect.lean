import ATL.Complexity.ImplicitScanSuffix

/-! Validate each live boundary. A completed prefix leaves its tail unrestricted. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise.Syntax (K Q pos)
variable {k : Nat}

def localOK (k : Nat) (w slots : Word) : Prop :=
  if slots = [] then True else ∃ d r, Token k w d r

def observe (k n s : Nat) (w : Word) (t : Nat) : Prop :=
  let y := scanner.runFrom (entry k n s w) t
  localOK k (y.stacks .src) (y.stacks .slots)

theorem halt {n s t : Nat} {w : Word} (h : n = 0 ∨ s = 0) (l : 1 ≤ t) :
    observe k n s w t ↔ localOK k w (ATSPrintIndex.unary s) := by
  have a : scanner.Path (entry k n s w) 1 (pos .done w n s 0 (indexWidth k) 0) := by
    rcases h with rfl | rfl
    · exact .step rfl
    · cases n <;> exact .step rfl
  unfold observe
  rw [scanner.stable a (b:=true) rfl l]
  rfl

theorem shift {w r : Word} {d : Nat} (h : Token k w d r)
    {t : Nat} (l : 2*w.length+1 ≤ t) (n s : Nat) :
    ∃ b, 2*r.length+1 ≤ b ∧ (observe k (n+1) (s+1) w t ↔ observe k n (s+d) r b) := by
  obtain ⟨i,u,e⟩ := h.step n s
  refine ⟨t-i,by omega,?_⟩
  unfold observe
  conv => lhs; rw [show t = i+(t-i) by omega,Program.runFrom_add,e]

theorem complete {s : Nat} {w : Word} (h : Forest k s w)
    (n t : Nat) (l : 2*w.length+1 ≤ t) : observe k n s w t := by
  induction n generalizing w s t with
  | zero =>
    rw [halt (.inl rfl) (by omega)]
    cases s with
    | zero => trivial
    | succ s =>
      obtain ⟨d,r,a,_⟩ := peel h
      exact ⟨d,r,a⟩
  | succ n ih =>
    cases s with
    | zero =>
      rw [halt (.inr rfl) (by omega)]
      trivial
    | succ s =>
      obtain ⟨d,r,a,g⟩ := peel h
      obtain ⟨b,u,e⟩ := shift a l n s
      exact e.mpr (ih g b u)

theorem sound (m : Nat) (w : Word) (s : Nat) (l : w.length ≤ m)
    (h : ∀ i ≤ m, ∃ t, 2*w.length+1 ≤ t ∧ observe k i s w t) : Forest k s w := by
  induction m generalizing w s with
  | _ =>
    obtain ⟨t,u,v⟩ := h 0 (Nat.zero_le _)
    rw [halt (.inl rfl) (by omega)] at v
    cases s with
    | zero => exact .nil _
    | succ s =>
      have a : ∃ d r, Token k w d r := v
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

theorem recognizes (k : Nat) (w : Word) :
    ((Wire.field k).run w).1.isSome = true ↔
      ∀ i : Fin (w.length+1), observe k i.val 1 w (2*w.length+1) := by
  rw [ATSPromise.Checked.success,← single]
  exact ⟨fun h i => complete h _ _ (Nat.le_refl _),fun h =>
    sound w.length w 1 (Nat.le_refl _) (fun i l => ⟨_,Nat.le_refl _,h ⟨i,by omega⟩⟩)⟩

end ATL.Complexity.Implicit.Reader
