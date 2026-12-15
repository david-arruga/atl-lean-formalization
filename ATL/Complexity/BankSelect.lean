import ATL.Complexity.BankFill

/-! The entry control selects one of the first three positive headers.
The skipped prefix is traversed only once. -/
namespace ATL.Complexity.BankSelect
open Encoding Block TickPath TapeView TapeSweep BankView BankCopy BankFill

def Skips (e : P) (u : Word) : Prop :=
  ∀ l r : Strip, Path (machine e) (view e l (raw 9 u ++ r)) u.length
    (view 4 ((raw 9 u).reverse ++ l) r)

theorem unary (e i j : P) (d : Positive) (l r : Strip)
    (live : (machine e).answer i = none)
    (one : (machine e).transition i (.input true) = ⟨i,.input true,.right⟩)
    (zero : (machine e).transition i (.input false) = ⟨j,.input false,.right⟩) :
    let a := positive.bits d
    Path (machine e) (view i l (raw 9 a ++ r)) a.length (view j ((raw 9 a).reverse ++ l) r) := by
  have x := forward (WidthReturn.plain d.val) (fun _ => Symbol.input true)
    (fun _ => Symbol.input true) l (.input false :: r) live (by intro; exact one)
  have y := join x (right _ _ live zero)
  simpa [positive,WidthEntry.header,WidthReturn.plain,raw] using y

theorem players : Skips 4 [] := fun _ _ => .refl _
theorem atoms (k : Positive) : Skips 3 (positive.bits k) :=
  fun l r => unary 3 3 4 k l r rfl rfl rfl

theorem states (k p : Positive) : Skips 2 (positive.bits k ++ positive.bits p) := by
  intro l r
  have x := unary 2 2 3 k l (raw 9 (positive.bits p) ++ r) rfl rfl rfl
  have y := unary 2 3 4 p ((raw 9 (positive.bits k)).reverse ++ l) r rfl rfl rfl
  simpa only [raw,List.map_append,List.reverse_append,List.length_append,List.append_assoc]
    using join x y

def cost (n : Nat) := 1+n+1+n+n*(2*(n+n)+3)+1+(n+1)

theorem quadratic (n : Nat) : cost n ≤ 4*(n+2)^2 := by
  simp only [cost,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_left_comm n 2]
  omega

variable {e : P} {u : Word}
theorem path (h : Skips e u) (d : Positive) (g w : Word) :
    let a := (u ++ positive.bits d) ++ g
    ∃ t ≤ cost a.length,
      Path (machine e) (view 0 (leftPart (d.val+1) 0 a) (suffix w)) t
        (view 7 (leftPart 1 d.val a) (suffix w)) := by
  let a := (u ++ positive.bits d) ++ g
  let b := WidthReturn.plain d.val
  let z := raw 9 g ++ tagged w
  have x := home e d.val a w
  have y := h (blanks (d.val+1)) (raw 9 b ++ .input false :: z)
  have eq : a = u ++ (b ++ false :: g) := by
    simp [a,b,positive,WidthEntry.header]
  rw [show raw 9 a ++ tagged w = raw 9 u ++ (raw 9 b ++ .input false :: z) by
    simp [eq,raw,z]] at x
  obtain ⟨t,le,s⟩ := loop e d.val 0 u (.input false :: z)
  rw [Nat.zero_add] at s
  have m := right (leftPart 1 d.val (u ++ b)) z (M := machine e)
    (p := 4) (q := 6) (x := .input false) (y := .input false) rfl rfl
  have f := advance e 1 d.val (u ++ positive.bits d) g w
  rw [show leftPart 1 d.val (u ++ positive.bits d) =
      .input false :: leftPart 1 d.val (u ++ b) by simp [leftPart,raw,positive,WidthEntry.header,b]] at f
  have all := join (join (join (join x y) s) m) f
  refine ⟨_,?_,all⟩
  have len : a.length = u.length+d.val+1+g.length := by simp [a,positive,putHeader_length]; omega
  have lt := Nat.le_trans le (Nat.mul_le_mul (show d.val ≤ a.length by omega)
    (show 2*(u.length+d.val+0+d.val)+3 ≤ 2*(a.length+a.length)+3 by omega))
  change _ ≤ cost a.length
  unfold cost
  omega

end ATL.Complexity.BankSelect
