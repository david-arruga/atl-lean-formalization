import ATL.Complexity.ATSClauseCNF
import ATL.Complexity.Numbering
import ATL.Encoding.ListedLength
import ATL.Encoding.ListedCertCorrect

/-! MC-011. One blocking bit per player and potential destination,
followed by a contiguous block for each player's menu. The selector
for a repeated proposal is distinct from its other occurrences. -/
namespace ATL.Complexity.ATSQuery
open Encoding
variable {k p q : Nat} (r : Listed.Row k p q)

def variables := k*q + Listed.choices r.menus

abbrev Choice (a : Fin k) := Fin (r.moves a).length
abbrev Assignment := Fin (variables r) → Bool
abbrev Lit := Fin (variables r) × Bool

def lengths := (List.finRange k).map fun a => (r.menus a).val
def before (i : Nat) := ((lengths r).take i).sum

theorem before_zero : before r 0 = 0 := rfl

theorem before_succ (a : Fin k) :
    before r (a.val+1) = before r a.val + (r.menus a).val := by
  have e : (lengths r)[a.val]? = some (r.menus a).val := by
    simp [lengths]
  rw [before,List.take_add_one,e,List.sum_append]
  simp [before]

theorem before_last : before r k = Listed.choices r.menus := by
  rw [before,List.take_of_length_le (by simp [lengths])]
  rfl

theorem before_mono {i j : Nat} (h : i ≤ j) (b : j ≤ k) :
    before r i ≤ before r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [before_succ r ⟨j,b⟩]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

def block (a : Fin k) (t : Fin q) : Fin (variables r) :=
  let v := ((Numbering.fin k).prod (Numbering.fin q)).encode (a,t)
  ⟨v.val,Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right ..)⟩

/-- The caller can supply a running offset instead of summing
the lengths of all earlier menus for each generated literal. -/
def position (a : Fin k) (d : Nat) (hd : d = before r a.val) (i : Choice r a) :
    Fin (variables r) :=
  ⟨k*q+(d+i.val),by
    have e := before_mono r a.isLt (Nat.le_refl k)
    rw [before_succ r a,before_last] at e
    unfold variables
    have : i.val < (r.menus a).val := i.isLt
    omega⟩

def pick (a : Fin k) (i : Choice r a) := position r a (before r a.val) rfl i

theorem pick_lt (a b : Fin k) (i : Choice r a) (j : Choice r b) (h : a.val < b.val) :
    (pick r a i).val < (pick r b j).val := by
  have e := before_mono r h (Nat.le_of_lt b.isLt)
  rw [before_succ] at e
  have : i.val < (r.menus a).val := i.isLt
  simp only [pick,position]
  omega

theorem pick_player (a b : Fin k) (i : Choice r a) (j : Choice r b)
    (h : pick r a i = pick r b j) : a = b := by
  have e := congrArg Fin.val h
  rcases Nat.lt_trichotomy a.val b.val with lo|eq|hi
  · have := pick_lt r a b i j lo
    omega
  · exact Fin.ext eq
  · have := pick_lt r b a j i hi
    omega

theorem pick_eq (a : Fin k) (i j : Choice r a) :
    pick r a i = pick r a j ↔ i = j := by
  simp [pick,position,Fin.ext_iff]

end ATL.Complexity.ATSQuery
