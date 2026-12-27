import ATL.Complexity.ImplicitStreamRows

/-! All three prefix readers have a total clock. Only valid prefixes promise a suffix. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

open Listed ATSPromise ATSRetained.Family

def link : Track → Option (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
  | .body .src => some (.inl ())
  | .body .count => some (.inr (.inl ()))
  | .rows => some (.inr (.inr (.inl ())))
  | .labels => some (.inr (.inr (.inr (.inl ()))))
  | .menus => some (.inr (.inr (.inr (.inr (.inl ())))))
  | .rules => some (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  | .body .width => some (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .dest => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (()))))))))
  | _ => none

def jump (m : Phase) (r p k a b z : Nat) (w : Word) :=
  ((table m).runFrom (atPos m w w.length r p k a b z 0)
    (10*w.length+4)).stacks (.body .src)

theorem total {X : Type} {C : Context X} {r p k a b z : X → Nat} {w : X → Word}
    (m : Phase) (h : Emit C w) (e : Num C r) (f : Num C p) (g : Num C k)
    (v : Num C a) (l : Num C b) (d : Num C z) :
    Emit C (fun x => jump m (r x) (p x) (k x) (a x) (b x) (z x) (w x)) := by
  have t := plus (product (constant C 10) (size h)) (constant C 4)
  have y := Sample.run (table m) link (.body .src)
    (h.pair ((size h).pair (e.pair (f.pair (g.pair (v.pair (l.pair d))))))) t
  have u (x : X) : (table m).enter link
    (Sum.elim (fun _ : Unit => w x)
      (Sum.elim (fun _ : Unit => unary (w x).length)
      (Sum.elim (fun _ : Unit => unary (r x))
      (Sum.elim (fun _ : Unit => unary (p x))
      (Sum.elim (fun _ : Unit => unary (k x))
      (Sum.elim (fun _ : Unit => unary (a x))
      (Sum.elim (fun _ : Unit => unary (b x))
      (fun _ : Unit => unary (z x))))))))) =
      atPos m (w x) (w x).length (r x) (p x) (k x) (a x) (b x) (z x) 0 := by
    unfold Program.enter atPos
    congr 1
    funext j
    cases j with
    | body i => cases i <;> rfl
    | _ => rfl
  simpa only [u,jump] using y

def pastMenus (n : Nat) := jump .menus 0 0 n 0 0 0
def pastRules (k q n : Nat) := jump .rules 0 0 k n (indexWidth k) (indexWidth q)
def pastRows (k p q n : Nat) := jump .rows n p k 0 (indexWidth k) (indexWidth q)

theorem menuBoundary : Checked.Boundary Field.positive pastMenus := by
  intro xs w
  have h := allMenus .menus xs w (sizes xs ++ w).length 0 0 0 0
  change jump .menus 0 0 xs.length 0 0 0 (sizes xs ++ w) = _
  unfold jump
  rw [Program.stable _ h (b:=true) rfl (by rw [List.length_append]; omega)]
  rfl

theorem ruleBoundary (k q : Nat) : Checked.Boundary (rule k q) (pastRules k q) := by
  intro xs w
  obtain ⟨j,_,h⟩ := rules .rules xs w _ 0 0 (Nat.le_refl _)
  have t : (table .rules).Path (atPos .rules w j 0 0 k 0 (indexWidth k) (indexWidth q) 0)
      1 (atPos .done w j 0 0 k 0 (indexWidth k) (indexWidth q) 0) := .step rfl
  change pastRules k q xs.length (series xs ++ w) = _
  unfold pastRules jump
  rw [Program.stable _ (h.trans t) (b:=true) rfl (by rw [List.length_append]; omega)]
  rfl

theorem rowBoundary (k p q : Nat) (hp : 0 < p) :
    Checked.Boundary (Wire.row k p q hp) (pastRows k p q) := by
  intro xs w
  obtain ⟨j,h⟩ := rows hp xs w _ (Nat.le_refl _)
  change pastRows k p q xs.length (lines hp xs ++ w) = _
  unfold pastRows jump
  rw [Program.stable _ h (b:=true) rfl (by rw [List.length_append]; omega)]
  rfl

end ATL.Complexity.Implicit.Stream
