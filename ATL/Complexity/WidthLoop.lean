import ATL.Complexity.WidthReturn

/-! Loop invariant for extracting the index width. A round consumes one
input digit, leaving half as many active cells for the next round. -/
namespace ATL.Complexity.WidthLoop
open Encoding TapeView TapeSweep TickPath WidthControl WidthPass WidthReturn

def rounds (d : Word) := (mass d).log2+1
def budget (n : Nat) := 4*n+12
def phaseStart (l : Strip) (d u w : Word) :=
  before l d (u.map tag ++ suffixCells w)

theorem last {d : Word} (h : ¬ 2 ≤ mass d) : rounds d = 1 := by
  rw [rounds,Nat.log2_def,if_neg h]

theorem more {d : Word} (h : 2 ≤ mass d) :
    rounds d = rounds (halve 0 d)+1 := by
  have e : mass (halve 0 d) = mass d / 2 := by simpa using quotient 0 d
  unfold rounds
  rw [Nat.log2_def (mass d),if_pos h,e]

theorem single (l : Strip) (d u w : Word) (b : Bool) :
    Path machine (phaseStart l d u (b :: w)) (d.length+2+(2*u.length+2))
      (prev (rewind (decide (2 ≤ mass d))) (bank l (halve 0 d))
        (zero :: ((u ++ [b]).map tag ++ suffixCells w))) :=
  join (outward ..) (mark ..)

theorem cycle (l : Strip) (d u w : Word) (b : Bool) (h : 2 ≤ mass d) :
    Path machine (phaseStart l d u (b :: w)) (2*d.length+2*u.length+6)
      (phaseStart l (halve 0 d) (u ++ [b]) w) := by
  have p := single l d u w b
  rw [decide_eq_true h] at p
  have q := join p (again ..)
  rw [size,show d.length+2+(2*u.length+2)+(d.length+2) =
    2*d.length+2*u.length+6 by omega] at q
  exact q

theorem final_round (l : Strip) (d u w : Word) (b : Bool) (h : ¬2 ≤ mass d) :
    Path machine (phaseStart l d u (b :: w)) (3*d.length+2*u.length+8)
      (done l d.length (u ++ [b]) w) := by
  have p := single l d u w b
  rw [decide_eq_false h] at p
  have q := join p (restore_count ..)
  rw [size] at q
  rw [show 3*d.length+2*u.length+8 =
    d.length+2+(2*u.length+2)+(2*d.length+4) by omega]
  exact q

theorem success (l : Strip) (d u z r : Word) (n : Nat)
    (len : z.length = rounds d) (cap : d.length+u.length+z.length ≤ n) :
    ∃ t ≤ z.length*budget n, Path machine (phaseStart l d u (z ++ r)) t
      (done l d.length (u ++ z) r) := by
  induction z generalizing d u with
  | nil => simp [rounds] at len
  | cons b z ih =>
    rw [List.length_cons] at cap len ⊢
    rw [Nat.succ_mul,List.cons_append]
    by_cases h : 2 ≤ mass d
    · rw [more h] at len
      obtain ⟨t,le,path⟩ := ih (halve 0 d) (u ++ [b]) (by omega)
        (by simp only [size,List.length_append,List.length_cons,List.length_nil]; omega)
      simp only [size,List.append_assoc,List.singleton_append] at path
      exact ⟨_,by unfold budget at *; omega,join (cycle l d u _ b h) path⟩
    · rw [last h] at len
      have e : z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst z
      exact ⟨3*d.length+2*u.length+8,by simp [budget]; omega,final_round l d u r b h⟩

theorem failure (l : Strip) (d u w : Word) (n : Nat)
    (short : w.length < rounds d) (cap : d.length+u.length+w.length ≤ n) :
    ∃ t ≤ (w.length+1)*budget n, ∃ y,
      Path machine (phaseStart l d u w) t y ∧ machine.answer y.control = some false := by
  induction w generalizing d u with
  | nil =>
    have p := join (outward l (u.map tag ++ [.blank]) d) (missing l _ u _)
    exact ⟨_,by simp [budget]; omega,_,p,rfl⟩
  | cons b w ih =>
    rw [List.length_cons] at short cap ⊢
    have h : 2 ≤ mass d := by
      by_cases h : 2 ≤ mass d
      · exact h
      · rw [last h] at short; omega
    rw [more h] at short
    obtain ⟨t,le,y,path,e⟩ := ih (halve 0 d) (u ++ [b]) (by omega)
      (by simp only [size,List.length_append,List.length_cons,List.length_nil]; omega)
    rw [Nat.succ_mul]
    exact ⟨2*d.length+2*u.length+6+t,by unfold budget at *; omega,y,
      join (cycle l d u w b h) path,e⟩

end ATL.Complexity.WidthLoop
