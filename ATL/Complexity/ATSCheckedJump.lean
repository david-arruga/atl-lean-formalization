import ATL.Complexity.ATSCheckedSample

/-! The prefix scanner may start on a malformed word. Its bounded
sample is sufficient for checking the next field, since only a
valid prefix must yield the correct suffix. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSRetained.Family Checked

def jump (s : Q) (r p k a q : Nat) (w : Word) :=
  ((scanner s).runFrom (pos s w r p k a 0 (indexWidth q) 0 0)
    (8*w.length+4)).stacks .src

theorem total {X : Type} {C : Context X} {r p k a q : X → Nat} {w : X → Word}
    (s : Q) (h : Emit C w) (e : Num C r) (f : Num C p) (g : Num C k)
    (v : Num C a) (z : Num C (fun x => indexWidth (q x))) :
    Emit C (fun x => jump s (r x) (p x) (k x) (a x) (q x) (w x)) := by
  have t := plus (product (constant C 8) (ATSRetained.Family.size h)) (constant C 4)
  have d := Sample.run (scanner s) link .src (h.pair (e.pair (f.pair (g.pair (v.pair z))))) t
  have b (x : X) : (scanner s).enter link (Sum.elim (fun _ : Unit => w x)
      (Sum.elim (fun _ : Unit => ATSPrintIndex.unary (r x))
      (Sum.elim (fun _ : Unit => ATSPrintIndex.unary (p x))
      (Sum.elim (fun _ : Unit => ATSPrintIndex.unary (k x))
      (Sum.elim (fun _ : Unit => ATSPrintIndex.unary (a x))
        (fun _ : Unit => ATSPrintIndex.unary (indexWidth (q x)))))))) =
      pos s (w x) (r x) (p x) (k x) (a x) 0 (indexWidth (q x)) 0 0 := by
    unfold Program.enter pos
    congr 1
    funext j
    cases j <;> rfl
  simpa only [b,jump] using d

theorem hit {s : Q} {r p k a q n : Nat} {u w : Word} {y : State Q K Bool}
    (h : (scanner s).Path (pos s (u ++ w) r p k a 0 (indexWidth q) 0 0) n y)
    (l : n ≤ 8*u.length+4) (d : y.control = .done) (b : y.stacks .src = w) :
    jump s r p k a q (u ++ w) = w := by
  have g : (scanner s).answer y.control = some true := by rw [d]; rfl
  unfold jump
  rw [Program.stable _ h g (by rw [List.length_append]; omega),b]

def pastActions (q n : Nat) := jump .actions 0 0 0 n q
def pastMenus (q n : Nat) := jump .menus 0 0 n 0 q
def pastRows (k p q n : Nat) := jump .rows n p k 0 q

theorem actionBoundary (q : Nat) : Boundary (Field.dest q).list (pastActions q) := by
  intro xs w
  have t := actions .actions xs w 0 0 0 0
  have f := menus (q:=q) .actions [] w 0 0 0
  have g : (scanner .actions).Path (pos .rows w 0 0 0 0 0 (indexWidth q) 0 0)
      1 (pos .done w 0 0 0 0 0 (indexWidth q) 0 0) := .step rfl
  exact hit (u:=proposals xs) ((t.trans f).trans g) (by simp [choices]; omega) rfl rfl

theorem menuBoundary (q : Nat) : Boundary (Wire.menu q) (pastMenus q) := by
  intro xs w
  have t := menus .menus xs w 0 0 0
  have f : (scanner .menus).Path (pos .rows w 0 0 (0+xs.length) 0 0 (indexWidth q) 0 0)
      1 (pos .done w 0 0 (0+xs.length) 0 0 (indexWidth q) 0 0) := .step rfl
  exact hit (u:=choices xs) (t.trans f) (by omega) rfl rfl

theorem rowBoundary (k p q : Nat) (hp : 0 < p) :
    Boundary (Wire.row k p q hp) (pastRows k p q) := by
  intro xs w
  exact hit (u:=lines hp xs) (rows hp xs w) (by omega) rfl rfl

end ATL.Complexity.ATSPromise.Skip
