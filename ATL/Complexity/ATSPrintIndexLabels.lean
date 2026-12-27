import ATL.Complexity.ATSPrintIndexAdapt

/-! Correctness of replacing a count by labels. Read the initial
prefix, invoke the child, then remove its count and restore both the
input word and the desired raw label prefix. -/
namespace ATL.Complexity.ATSPrintIndex.Prefix
open Encoding ATSStack Frame

variable {C A : Type} [DecidableEq A] (P : Program C A Bool) (R : Ports A) (B : Stacks A Bool)

local notation "box" => atBody (C := C) R B
local notation "go" => Program.Path (adapt P R)

theorem read (w t l s : Word) :
    go (box .start (input l w) t s) (2*l.length+1) (box (.call P.start) w t (l.reverse ++ s)) := by
  induction l generalizing s with
  | nil =>
    apply Program.Path.step
    dsimp only [adapt,Program.tick,atBody,instruction,tops,pair,Ports.load]
    simp only [if_true]
    exact ext rfl (edit_src R B .pop (false :: w) t) rfl
  | cons b l ih =>
    have h : go (box .start (input (b :: l) w) t s) 1 (box .bit (b :: input l w) t s) := by
      apply Program.Path.step
      dsimp only [adapt,Program.tick,atBody,instruction,tops,pair,Ports.load]
      simp only [if_true]
      exact ext rfl (edit_src R B .pop (input (b :: l) w) t) rfl
    have j : go (box .bit (b :: input l w) t s) 1 (box .start (input l w) t (b :: s)) := by
      apply Program.Path.step
      dsimp only [adapt,Program.tick,atBody,instruction,tops,pair,Ports.load]
      simp only [if_true]
      exact ext rfl (edit_src R B .pop (b :: input l w) t) rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((h.trans j).trans (ih (b :: s))).mono (by simp only [List.length_cons]; omega)

theorem returned (w t s : Word) (q : C) (h : P.answer q = some true) :
    go (box (.call q) w t s) 1 (box .strip w t s) := by
  apply Program.Path.step
  dsimp only [adapt,Program.tick,atBody,instruction]
  rw [h]
  exact ext rfl rfl rfl

theorem strip (w t s : Word) (n : Nat) :
    go (box .strip w (putHeader n t) s) (n+1) (box .restore (false :: w) t s) := by
  induction n with
  | zero =>
    apply Program.Path.step
    dsimp only [adapt,Program.tick,atBody,instruction,tops,pair,Ports.load]
    simp only [if_true,if_neg (Ne.symm R.ne)]
    exact ext rfl (edit_both R B (.push false) .pop w (false :: t)) rfl
  | succ n ih =>
    have p : go (box .strip w (putHeader (n+1) t) s) 1 (box .strip w (putHeader n t) s) := by
      apply Program.Path.step
      dsimp only [adapt,Program.tick,atBody,instruction,tops,pair,Ports.load]
      simp only [if_true,if_neg (Ne.symm R.ne)]
      exact ext rfl (edit_dst R B .pop w (putHeader (n+1) t)) rfl
    exact (p.trans ih).mono (by omega)

theorem restore (w t l : Word) :
    go (box .restore w t l.reverse) (2*l.length+1) (box (.done true) (labels l ++ w) (l ++ t) []) := by
  induction l using IndexOrder.snoc_induction generalizing w t with
  | nil => exact .step (ext rfl rfl rfl)
  | append_singleton l b ih =>
    have p : go (box .restore w t (b :: l.reverse)) 1 (box .tag (b :: w) (b :: t) l.reverse) :=
      .step (ext rfl (edit_both R B (.push b) (.push b) w t) rfl)
    have h : go (box .tag (b :: w) (b :: t) l.reverse) 1
        (box .restore (true :: b :: w) (b :: t) l.reverse) :=
      .step (ext rfl (edit_src R B (.push true) (b :: w) (b :: t)) rfl)
    have e : ∀ a, labels (a ++ [b]) = labels a ++ [true,b] := by
      intro a
      induction a with
      | nil => rfl
      | cons c a j => exact congrArg (fun r => true :: c :: r) j
    rw [e,List.reverse_append,List.append_assoc,List.append_assoc]
    exact ((p.trans h).trans (ih (true :: b :: w) (b :: t))).mono
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

theorem replace (w out l : Word) (n cost : Nat)
    (h : Writes P R B w (putHeader n [] ++ out) cost) :
    Writes (adapt P R) (layer R) (pair B []) (input l w) (l ++ out)
      (4*l.length+cost+n+4) := by
  intro t
  obtain ⟨q,a,j⟩ := h t
  rw [List.append_assoc,← putHeader_append,List.nil_append] at j
  have x := read P R B w t l []
  rw [List.append_nil] at x
  have y := lift_path P R l.reverse j
  have z := returned P R B w (putHeader n (out ++ t)) l.reverse q a
  have u := strip P R B w (out ++ t) l.reverse n
  have v := restore P R B (false :: w) (out ++ t) l
  refine ⟨.done true,rfl,?_⟩
  rw [load_layer,load_layer,List.append_assoc]
  exact ((((x.trans y).trans z).trans u).trans v).mono (by omega)

end ATL.Complexity.ATSPrintIndex.Prefix
