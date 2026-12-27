import ATL.Complexity.ImplicitOrdered

/-! Reuse the postfix stack interpreter for the signed matrix.
Both polarities are supplied in the data band. This local price
starts after writing instructions and preparing the assignment. -/
namespace ATL.Complexity.Implicit.Boolean
open Encoding Guarded Listed.Relation.VM
variable {n : Nat}

def atBit (v : Assignment n) (i : Fin (n*2)) :=
  v ⟨i.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr i.isLt⟩ == (i.val%2 == 1)

def data (v : Assignment n) := List.ofFn (atBit v)
def address (l : Fin n × Bool) := l.1.val*2+l.2.toNat

theorem limit (l : Fin n × Bool) : address l < n*2 := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [address,Bool.toNat] <;> omega

theorem lookup (v : Assignment n) (l : Fin n × Bool) :
    (data v)[address l]? = some (v l.1 == l.2) := by
  have t := limit l
  rw [data,List.getElem?_ofFn]
  simp only [t,↓reduceDIte,atBit]
  obtain ⟨i,b⟩ := l
  have e : (i.val*2+b.toNat)/2 = i.val := by cases b <;> simp [Bool.toNat] <;> omega
  have d : (i.val*2+b.toNat)%2 = b.toNat := by cases b <;> simp [Bool.toNat] <;> omega
  simp only [address,e,d,Fin.eta]
  cases b <;> rfl

theorem execute (f : Boolean.Formula n) (v : Assignment n) (w o a : Word) :
    run (f.time address) (ready (f.bits address ++ w) (data v) o a) =
      ready w (data v) o (satisfy f v::a) :=
  Expr.execute address _ _ (lookup v) f w o a

theorem cost (f : Boolean.Formula n) :
    (f.bits address).length ≤ f.time address ∧ f.time address ≤ (2*(n*2)+6)*f.nodes :=
  ⟨Expr.size _ _,Expr.bound address (n*2) limit f⟩

end ATL.Complexity.Implicit.Boolean
