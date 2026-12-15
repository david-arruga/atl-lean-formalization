import ATL.Complexity.PaintLink

/-! Framing facts for the mask distributor. Each wheel read may
change the first track to the right of the stop cell only. -/
namespace ATL.Complexity.PaintBoard
open Encoding PairCell PaintCell DecisionLink MenuLayout MenuSweep MaskRound
  MenuCarry MaskStream LeftWindow WidthPass

variable {k : Nat}
structure Board (k : Nat) where
  d : Menus k
  l : WidthControl.Strip
  r : WidthControl.Strip
  tail : WidthControl.Strip

variable (a : Board k)

def top := MenuCall.pos a.l a.d
def base : Int := top a - width a.d
def data := MenuCall.frame a.l (fresh a.d) a.tail
def wheel (u v : Word) := MenuCall.frame a.l (fresh a.d) (WheelControl.row u v a.r)

theorem ready : Ready a.d (fresh a.d) := (layout a.d).1

theorem size : (marks (fresh a.d)).length = width a.d := (bound (ready a)).2.2

theorem full : Has (data a) (top a) (marks (fresh a.d)) :=
  ((LeftWindow.append ..).mp (menu (ready a) a.l a.tail).1).1

theorem binary : ∀ j, base a < j → j ≤ top a → data a j = zero ∨ data a j = one :=
  MenuGeometry.binary (d := a.d) (full a)

theorem equal (r : WidthControl.Strip) (j : Int) (lo : base a < j) (hi : j ≤ top a) :
    MenuCall.frame a.l (fresh a.d) r j = data a j := by
  have p := ((LeftWindow.append ..).mp (menu (ready a) a.l r).1).1
  exact MenuGeometry.same p (full a) j (by rw [size]; exact lo) hi

theorem first {i : Int} {ds : Digits} (h : Has (data a) i (marks ds))
    (eq : i-(marks ds).length = base a) (le : i ≤ top a) (r : WidthControl.Strip) :
    MenuCall.frame a.l (fresh a.d) r i = if base a < i then zero else guardCell := by
  cases ds with
  | nil =>
    simp [marks] at eq
    rw [eq,if_neg (by omega)]
    have p := ((LeftWindow.append ..).mp (menu (ready a) a.l r).1).2
    rw [size,Has] at p
    exact p.1
  | cons x ds =>
    obtain ⟨u,b⟩ := x
    rw [marks,List.length_append,MenuSweep.size] at eq
    have lt : base a < i := by omega
    rw [equal a r i lt le,if_pos lt]
    rw [marks,LeftWindow.append,UnaryAgreement.split,Has] at h
    exact h.1.1

def single (du : Bool) (mode : Bool → Bool) :=
  PaintLink.choose (fun b => PaintCell.machine du (mode b)) (PairLift.lift false WheelControl.machine)

def state (du : Bool) (m t : Bits) (i : Int) (u v : Word) :=
  overlay du m t (data a) (base a) (top a) i (wheel a u v)

theorem step (du : Bool) (mode : Bool → Bool) (m t : Bits) (i : Int) (u v : Word) (b : Bool)
    (p q : Nat) (ds : Digits) (h : Has (data a) i (marks ((p,q)::ds)))
    (eq : i-(marks ((p,q)::ds)).length = base a) (le : i ≤ top a) (bit : t i = mode b) :
    let j := i-(digit p q).length
    ∃ n ≤ 2*u.length+6+(2*width a.d+2),
      Call (single du mode) (top a) (state a du m t i u (b::v)) n
        (decide (base a < j)) (top a)
        (overlay du m t (data a) (base a) (top a) j
          (MenuCall.frame a.l (fresh a.d) (WheelRead.after u b v a.r))) := by
  let j := i-(digit p q).length
  have l : j < i := by unfold j; rw [MenuSweep.size]; omega
  rw [marks,List.length_append,Int.natCast_add] at eq
  have e : j-(marks ds).length = base a := by unfold j; omega
  have lo : base a ≤ j := by omega
  have h' := h
  rw [marks,LeftWindow.append] at h'
  let r := WheelRead.after u b v a.r
  have a0 : data a i = zero := by
    rw [marks,LeftWindow.append,UnaryAgreement.split,Has] at h
    exact h.1.1
  have z := PaintRound.call du m t (data a) (base a) (top a) i j
    (MenuCall.frame a.l (fresh a.d) r) lo l le a0
    (fun x y w => MenuGeometry.gap h x y w (binary a x (by omega) (by omega)))
    (equal a r) (binary a) (first a h'.2 e (by omega) r) (menu (ready a) a.l r).2
  rw [bit] at z
  have read := PaintLink.lift du m t (data a) (base a) (top a) i
    (WheelRead.call a.l a.r (ready a) u v b)
  refine ⟨_,?_,PaintLink.call (fun y => PaintCell.machine du (mode y)) read z⟩
  unfold base at lo
  omega

end ATL.Complexity.PaintBoard
