import ATL.Complexity.SATEqual

/-! Delete all four flags after either exit. The original constructor
marks survive, and the head returns to the second exclusive end. -/
namespace ATL.Complexity.SATClear
open Encoding SATPins SATSeek SATPair DecisionLink DecisionSeq

abbrev erase (k : Key) := follow (seek k) (write k false .stay)
abbrev cleanup := follow (erase .left) (follow (erase .right)
  (follow (erase .firstEnd) (erase .secondEnd)))
abbrev machine := BooleanLink.machine (fun b _ => b) SATEqual.machine cleanup

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem remove (p : Pins) (k : Key) (i j : Nat) (le : i ≤ B) (h : p k = some j) :
    Call (erase k) i (store p s) (i+6+j+1+1) true j (store (update p k none) s) := by
  have a := SATPins.change p s j k false .stay (.inr h)
  simp only [Motion.offset,Int.add_zero] at a
  exact pass (find x p k i j le h) a

theorem clear (i j a b : Nat) (hi : i ≤ B) (hj : j ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    ∃ t ≤ 8*B+32, Call cleanup j (store (pair i j a b) s) t true b (store empty s) := by
  let p := pair i j a b
  let q := update p .left none
  let r := update q .right none
  let u := update r .firstEnd none
  have e : update u .secondEnd none = empty := by funext k; cases k <;> rfl
  have path := pass (remove x p .left j i hj rfl) (pass (remove x q .right i j hi rfl)
    (pass (remove x r .firstEnd j a hj rfl) (remove x u .secondEnd a b ha rfl)))
  rw [e] at path
  exact ⟨_,by omega,path⟩

def budget (n : Nat) := (n+1)*SATEqual.price n + (8*n+32)

theorem compare (i j a b : Nat) (hi : i ≤ a) (hj : j ≤ b) (ha : a ≤ B) (hb : b ≤ B) :
    let w := encodeFormula x
    ∃ t ≤ budget w.length, Call machine i (store (pair i j a b) s) t
      (SATEqual.part w i a == SATEqual.part w j b) b (store empty s) := by
  obtain ⟨t,le,l,hl,r,hr,path⟩ := SATEqual.loop x a b ha hb i j hi hj
  obtain ⟨u,hu,rest⟩ := clear x l r a b (Nat.le_trans hl ha) (Nat.le_trans hr hb) ha hb
  have cap := Nat.le_trans le (Nat.mul_le_mul_right (SATEqual.price B)
    (show a-i+1 ≤ B+1 by omega))
  exact ⟨_,Nat.add_le_add cap hu,BooleanLink.call (fun b _ => b) path rest⟩

end ATL.Complexity.SATClear
