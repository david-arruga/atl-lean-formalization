import ATL.Complexity.CounterPairs

/-! A digit seen from the right consists of a delimiter followed by
spent units and then at least one unused unit. -/
namespace ATL.Complexity.UnaryAgreement
open WidthControl WidthPass WidthReturn CountControl MenuCarry TapeView

def body (i a : Nat) := used i ++ units (a+1)

theorem split (i a : Nat) : digit i a = zero :: body i a := rfl

theorem width (i a : Nat) : (body i a).length = i+a+1 := by
  simp [body,used,units,raw,plain,Nat.add_assoc]

theorem alphabet (i a : Nat) (x : Cell3) (mem : x ∈ body i a) :
    x = spent ∨ x = one := by
  simp [body,used,units,raw,plain] at mem
  grind

theorem count (i a : Nat) : ((body i a).filter (· == spent)).length = i := by
  simp [body,used,units,raw,plain,spent]

theorem same {i a j r : Nat} (h : i+a = j+r) :
    body i a = body j r ↔ i = j := by
  constructor
  · intro e
    rw [← count i a,e,count]
  · intro e
    have := show a = r by omega
    rw [e,this]

theorem masked {i a j r : Nat} (h : i+a = j+r) (b : Bool) :
    (!b || body i a == body j r) = (!b || i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp [same h]

end ATL.Complexity.UnaryAgreement
