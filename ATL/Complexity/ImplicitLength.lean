import ATL.Complexity.ImplicitLanguage

/-! Exact size of the two-state image. Unary guard constants are
zero or one on this family. Each literal also pays a full player
address. The bound concerns length, prior to physical printing. -/
namespace ATL.Complexity.Implicit.Wire
open Encoding Guarded Listed Boolean Listed.Relation.VM
variable {k : Nat}

theorem menu_length (k : Nat) :
    ((Field.positive.directory k).bits (binary k)).length = 3*k := by
  change ((List.finRange k).flatMap (fun _ => [true,true,false])).length = _
  have l (xs : List (Fin k)) :
      (xs.flatMap (fun _ => [true,true,false])).length = 3*xs.length := by
    induction xs <;> simp [ *] <;> omega
  rw [l,List.length_finRange]

theorem row_length (f : Boolean.Formula k) (t : Fin 2) :
    ((row k 1 2 (by decide)).bits (Boolean.row f t)).length =
      3*k + (put (Boolean.guard f) []).length + 5 := by
  change ([target t] ++ ((Field.positive.directory k).bits (binary k) ++
    (([true,false] ++ ((put (Boolean.guard f) [] ++ putIndex (1 : Fin 2) []) ++ [])) ++
      putIndex (0 : Fin 2) []))).length = _
  simp only [List.length_append,menu_length,putIndex_length,List.length_cons,List.length_nil]
  have e : indexWidth 2 = 1 := rfl
  omega

theorem exact_length (c : Assignment k) (f : Boolean.Formula k) (h : 0 < k) :
    (printQuery c f h).length = 8*k+24+2*(put (Boolean.guard f) []).length := by
  let b := fun t => (row k 1 2 (by decide)).bits (Boolean.row f t)
  change ((putHeader k [] ++ ([true,false] ++ ([true,true,false] ++
    (putIndex (0 : Fin 2) [] ++ (b 0 ++ (b 1 ++ [])))))) ++
    putTree (.next (Vector.ofFn c) (.atom (0 : Fin 1))) []).length = _
  simp only [List.length_append,b,row_length,putHeader_length,putIndex_length,putTree_length,
    InputFormula.payloadBits,List.length_cons,List.length_nil]
  have e : indexWidth 2 = 1 := rfl
  have g : indexWidth 1 = 1 := rfl
  omega

theorem addresses (f : Boolean.Formula k) :
    extra (Boolean.guard f) ≤ (indexWidth k+2)*f.nodes := by
  induction f with
  | lit b => cases b <;> simp [Boolean.guard,extra]
  | read l =>
    obtain ⟨i,b⟩ := l
    cases b <;> simp [Boolean.guard,extra,Expr.nodes,Bool.toNat] <;> omega
  | gate b f g ih jh =>
    cases b <;> simp only [Boolean.guard,extra,Expr.nodes,Nat.mul_add] <;> omega

theorem bound (c : Assignment k) (f : Boolean.Formula k) (h : 0 < k) :
    (printQuery c f h).length ≤ 8*k+24+2*((indexWidth k+8)*f.nodes) := by
  rw [exact_length,length,List.length_nil,Nat.add_mul (indexWidth k)]
  have l := addresses f
  rw [Nat.add_mul] at l
  have := linear f
  omega

end ATL.Complexity.Implicit.Wire
