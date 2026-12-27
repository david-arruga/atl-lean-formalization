import ATL.Complexity.ATSCellTrace

/-! Address a genuine occurrence by its entire remaining suffix.
The same subformula at different occurrences can have distinct
addresses. No syntactic equality test on trees is needed. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed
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

namespace Rule
variable (R : Rule)

theorem atCell (a : Stable R (wire s) h) (ok : s.Valid) (g : Within s w)
    (l : j ≤ width s) (i : Fin s.states.val) :
    ∃ u, Before s h u w j i ∧ (bit h (addr s w j i) = true ↔
      ∃ z : Word, z.length = base (wire s) ∧ R.run s u w z i j) := by
  have f := Nat.lt_of_le_of_lt l (width_lt s)
  have b : addr s w j i < span (wire s)-1 :=
    space (w:=wire s) g.length f (location i)
  obtain ⟨u,t,e⟩ := question R a ok (r:=addr s w j i) (by unfold addr slot; omega) (by omega)
  obtain ⟨m,n,d⟩ := unpack w.length f (location i)
  refine ⟨u,t,?_⟩
  rw [e]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  unfold addr at b
  simp only [body,Nat.ne_of_lt b,false_and,false_or,not_false_eq_true,true_and,
    dispatch,addr,m,n,d,g.window_eq]
  exact ⟨by rintro ⟨x,e,t⟩; cases Fin.ext e; exact t,fun h => ⟨_,rfl,h⟩⟩

end Rule

theorem atCell (a : Stable (wire s) h) (ok : s.Valid) (g : Within s w)
    (l : j ≤ width s) (i : Fin s.states.val) :
    ∃ u, Before s h u w j i ∧ (bit h (addr s w j i) = true ↔
      ∃ z : Word, z.length = base (wire s) ∧ gateAt s u w z i j) :=
  Rule.atCell standard a ok g l i

def Stored (s : Source) (h w : Word) (j : Nat) (t : ATSOracle.Region s) :=
  ∀ i, bit h (addr s w j i) = t[i.val]

theorem Before.child_eq {t : ATSOracle.Region s} (b : Before s h u w j i)
    (l : v.length < w.length) (g : Stored s h v (width s) t) (x : Fin s.states.val) :
    bit u (addr s v (width s) x) = t[x.val] :=
  (b _ (earlierChild j i.val l (width_lt s) (location x))).trans (g x)

theorem Before.previous {t : ATSOracle.Region s} (b : Before s h u w (j+1) i)
    (g : Stored s h w j t) (x : Fin s.states.val) :
    bit u (addr s w j x) = t[x.val] :=
  (b _ (earlierRound w.length i.val (Nat.lt_succ_self j) (location x))).trans (g x)

end ATL.Complexity.ATSCell
