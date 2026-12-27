import ATL.Complexity.ImplicitCellController

/-! Real child windows and previous layers only use earlier replies. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable {s : Source} {w h u v : Word} {j : Nat} {i : Fin s.states.val}

def Within (s : Source) (w : Word) := ∃ pre, putTree s.formula [] = pre ++ w

theorem Within.drop (a : Within s (u ++ w)) : Within s w := by
  obtain ⟨p,e⟩ := a
  exact ⟨p ++ u,by rw [e,List.append_assoc]⟩

theorem Within.length (a : Within s w) : w.length < rad s := by
  obtain ⟨p,e⟩ := a
  have t := size_lt s
  rw [size,e,List.length_append] at t
  omega

theorem Within.window_eq (a : Within s w) : window s w.length = w := by
  obtain ⟨p,e⟩ := a
  rw [window,size,e,List.length_append,Nat.add_sub_cancel,List.drop_left]

def addr (s : Source) (w : Word) (j : Nat) (i : Fin s.states.val) :=
  slot (rad s) w.length j i.val

def Before (s : Source) (h u w : Word) (j : Nat) (i : Fin s.states.val) :=
  ∀ n, n < addr s w j i → bit u n = bit h n

theorem location (i : Fin s.states.val) : i.val < rad s :=
  Nat.lt_trans i.isLt (width_lt s)


theorem Rule.atCell {R : Rule} (a : R.Stable (wire s) h) (g : Within s w)
    (l : j ≤ width s) (i : Fin s.states.val) :
    ∃ (u : Word) (n : Nat), rad s ≤ n ∧ Before s h u w j i ∧
      (bit h (addr s w j i) = true ↔ Both n (fun x y => R.run s u w x y i j)) := by
  have f := Nat.lt_of_le_of_lt l (width_lt s)
  have b : addr s w j i < span (wire s)-1 :=
    space (w:=wire s) g.length f (location i)
  obtain ⟨u,n,t,c,e⟩ := Rule.question a (r:=addr s w j i) (by omega)
  obtain ⟨m,o,d⟩ := unpack w.length f (location i)
  refine ⟨u,n,t,c,e.trans (congrBoth ?_)⟩
  intro x y
  unfold addr at b
  simp only [Rule.body,Nat.ne_of_lt b,false_and,false_or,not_false_eq_true,true_and,
    Rule.dispatch,addr,m,o,d,g.window_eq]
  exact ⟨by rintro ⟨x,e,t⟩; cases Fin.ext e; exact t,fun h => ⟨_,rfl,h⟩⟩

def Stored (s : Source) (h w : Word) (j : Nat) (P : Fin s.states.val → Prop) :=
  ∀ i, bit h (addr s w j i) = true ↔ P i

variable {P : Fin s.states.val → Prop}

theorem Before.read (b : Before s h u w j i)
    (l : v.length < w.length) (g : Stored s h v (width s) P) (x : Fin s.states.val) :
    child s u v x ↔ P x := by
  unfold child
  rw [b _ (earlierChild j i.val l (width_lt s) (location x))]
  exact g x

theorem Before.previous (b : Before s h u w (j+1) i)
    (g : Stored s h w j P) (x : Fin s.states.val) :
    bit u (addr s w j x) = true ↔ P x := by
  rw [addr,b _ (earlierRound w.length i.val (Nat.lt_succ_self j) (location x))]
  exact g x

theorem strategic (c : Mask s) (r : Word) {n : Nat} (l : rad s ≤ n)
    (e : ∀ x, bit u (addr s w j x) = true ↔ P x) :
    Both n (fun x y => query s u (c.toList ++ r) x y i w.length j) ↔
      s.model.cpre (InputFormula.members c) P i := by
  rw [queryIff _ _ _ _ _ _ _ l]
  have eq : (fun t => bit u (slot (rad s) w.length j t.val) = true) = P :=
    funext fun x => propext (e x)
  erw [eq]

end ATL.Complexity.Implicit.Cells
