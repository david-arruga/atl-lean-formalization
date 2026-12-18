import ATL.Complexity.GeneralHard
import ATL.Encoding.SignatureWords

/-! Extend each instruction by one absent player. The token sequence
also describes streams with missing children or extra roots. -/
namespace ATL.Complexity.FreshCode
open Encoding Instructions OpPositions TreeScan
variable {k p : Nat}

def pad (v : Vector Bool k) : Vector Bool (k+1) :=
  Vector.ofFn (Fin.cases false (fun a => v[a.val]))

theorem cells (v : Vector Bool k) : (pad v).toList = false :: v.toList := by
  apply List.ext_getElem
  · simp
  intro i h g
  cases i <;> simp [pad]

def wide : Op k p → Op (k+1) p
  | .atom a => .atom a
  | .neg => .neg
  | .disj => .disj
  | .next v => .next (pad v)
  | .always v => .always (pad v)
  | .until v => .until (pad v)

theorem size (o : Op k p) : (put (wide o) []).length ≤ (put o []).length+1 := by
  cases o <;> simp [wide,put] <;> omega

theorem degree (o : Op k p) : arity (wide o) = arity o := by cases o <;> rfl

theorem tree (f : InputFormula k p) : (code f).map wide = code f.withOutsider := by
  induction f <;> simp only [code,InputFormula.withOutsider,List.map_cons,List.map_append,
    List.map_nil,wide, *] <;> rfl

theorem reflect (ops : List (Op k p)) (n : Nat)
    (h : Forest (k+1) p n (bits (ops.map wide))) : Forest k p n (bits ops) := by
  induction ops generalizing n with
  | nil => cases n with
    | zero => exact .nil
    | succ n => obtain ⟨_,_,e,_⟩ := peel h; contradiction
  | cons o os ih =>
    cases n with
    | zero =>
      have eq : ∀ {w : Word}, Forest (k+1) p 0 w → w = [] := by intro w z; cases z; rfl
      have e := eq h
      have a := (progress (token_put (wide o) (bits (os.map wide)))).1
      change put (wide o) (bits (os.map wide)) = [] at e
      rw [e,List.length_nil] at a
      omega
    | succ n =>
      obtain ⟨d,r,e,rest⟩ := peel h
      change token _ _ (put (wide o) (bits (os.map wide))) = _ at e
      rw [token_put,degree] at e
      cases e
      exact prepend (token_put o (bits os)) (ih _ rest)

end ATL.Complexity.FreshCode
