import ATL.Complexity.ATSPrintIndexCall

/-! Framing passes for a list of input records. The copied source is
restored incrementally while a single child body is in use. -/
namespace ATL.Complexity.ATSPrintIndex.Frame
open Encoding ATSStack

def payload (w : Word) := w.flatMap (fun b => [b,true])

def Boundary (p : Word) := p = [] ∨ ∃ u, p = false :: u

variable {Q K : Type} [DecidableEq K]
  (P : Program Q K Bool) (R : Ports K) (B : Stacks K Bool)

local notation "box" => atBody (Q := Q) R B
local notation "go" => Program.Path (wrap P R)

theorem flip (s p t : Word) :
    go (box .flip s p [] [] t) (s.length+1) (box .next [] (s.reverse ++ p) [] [] t) := by
  induction s generalizing p with
  | nil => exact .step (ext rfl rfl rfl rfl rfl)
  | cons b s ih =>
    have u : go (box .flip (b :: s) p [] [] t) 1 (box .flip s (b :: p) [] [] t) :=
      .step (ext rfl rfl rfl rfl rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (u.trans (ih (b :: p))).mono (by simp only [List.length_cons]; omega)

theorem pull (w s p c i t : Word) (h : Boundary p) :
    go (box .tag s ((payload w).reverse ++ p) c i t) (2*w.length+1)
      (box (.call P.start) (payload w ++ s) p c (w ++ i) t) := by
  induction w using IndexOrder.snoc_induction generalizing s i with
  | nil =>
    rcases h with rfl | ⟨v,rfl⟩ <;> exact .step (ext rfl rfl rfl rfl rfl)
  | append_singleton w b ih =>
    have x : payload (w ++ [b]) = payload w ++ [b,true] := List.flatMap_append
    rw [x,List.reverse_append,List.append_assoc,List.append_assoc,List.append_assoc]
    have a : go (box .tag s (true :: b :: ((payload w).reverse ++ p)) c i t) 1
        (box .bit (true :: s) (b :: ((payload w).reverse ++ p)) c i t) :=
      .step (ext rfl rfl rfl rfl rfl)
    have j : go (box .bit (true :: s) (b :: ((payload w).reverse ++ p)) c i t) 1
        (box .tag (b :: true :: s) ((payload w).reverse ++ p) c (b :: i) t) :=
      .step (ext rfl (edit_src R B (.push b) i t) rfl rfl rfl)
    exact ((a.trans j).trans (ih (b :: true :: s) (b :: i))).mono (by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega)

theorem returned (s p c i t : Word) (q : Q) (h : P.answer q = some true) :
    go (box (.call q) s p c i t) 1 (box .clear s p (true :: c) i t) := by
  apply Program.Path.step
  dsimp only [wrap,Program.tick,atBody,outer,instruction]
  rw [h]
  exact ext rfl rfl rfl rfl rfl

theorem clear (s p c i t : Word) :
    go (box .clear s p c i t) (i.length+1) (box .next s p c [] t) := by
  induction i with
  | nil =>
    apply Program.Path.step
    dsimp only [wrap,Program.tick,atBody,outer,instruction,tops,extras,Ports.load]
    simp only [if_true]
    exact ext rfl rfl rfl rfl rfl
  | cons b i ih =>
    have j : go (box .clear s p c (b :: i) t) 1 (box .clear s p c i t) := by
      apply Program.Path.step
      dsimp only [wrap,Program.tick,atBody,outer,instruction,tops,extras,Ports.load]
      simp only [if_true]
      exact ext rfl (edit_src R B .pop (b :: i) t) rfl rfl rfl
    exact (j.trans ih).mono (by simp only [List.length_cons]; omega)

theorem header (s t : Word) (n : Nat) :
    go (box .header s [] (unary n) [] t) (n+1)
      (box (.done true) s [] [] [] (unary n ++ t)) := by
  induction n generalizing t with
  | zero => exact .step (ext rfl rfl rfl rfl rfl)
  | succ n ih =>
    have h : go (box .header s [] (unary (n+1)) [] t) 1
        (box .header s [] (unary n) [] (true :: t)) :=
      .step (ext rfl (edit_dst R B (.push true) [] t) rfl rfl rfl)
    have e : unary (n+1) ++ t = unary n ++ (true :: t) := by
      unfold unary
      rw [← List.replicate_append_replicate,List.append_assoc]; rfl
    rw [e]
    exact (h.trans (ih (true :: t))).mono (by omega)

theorem finish_header (s t : Word) (n : Nat) :
    go (box .next s [] (unary n) [] t) (n+2)
      (box (.done true) s [] [] [] (putHeader n [] ++ t)) := by
  have h : go (box .next s [] (unary n) [] t) 1
      (box .header s [] (unary n) [] (false :: t)) :=
    .step (ext rfl (edit_dst R B (.push false) [] t) rfl rfl rfl)
  have e : putHeader n [] = unary n ++ [false] := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [putHeader,ih]; rfl
  rw [e,List.append_assoc,List.singleton_append]
  exact (h.trans (header P R B s _ n)).mono (by omega)

end ATL.Complexity.ATSPrintIndex.Frame
