import ATL.Complexity.ImplicitChallengeRows

/-! The formula printer iterates one fixed prefix with two masks, then prints a single terminal atom. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat}

def atomBits (i : Fin 3) := putTree (.atom i : InputFormula 1 3) []
def chunk (m l : Nat) :=
  [true,false,true] ++ ((mask m l).toList ++ (atomBits 2 ++
  ([false,true,false] ++ (atomBits 0 ++ ([false,false,true,false,true,false,false,false,true] ++
  (atomBits 1 ++ ([false,false,true,false,true,true] ++ ((mask m l).toList ++ [false,false,true]))))))))

theorem printQuery (m l n : Nat) :
    putTree (query m l n) [] = (List.finRange n).flatMap (fun _ => chunk m l) ++ atomBits 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    simp only [List.append_assoc,← ih]
    simp only [List.append_assoc,chunk,atomBits,query,putTree,List.cons_append,
      List.nil_append,← putIndex_append]

theorem emitQuery {u : X → Nat} (a : Num C d) (b : Num C q) (c : Num C u) :
    Emit C (fun x => putTree (query (d x) (u x) (q x)) []) := by
  have t : Emit C (fun x => (mask (d x) (u x)).toList) := Projection.mask (plus a (constant C 1)) c
  have r : Emit C (fun x => chunk (d x) (u x)) :=
    append (fixed C _) (append t (append (fixed C _) (append (fixed C _) (append (fixed C _)
      (append (fixed C _) (append (fixed C _) (append (fixed C _) (append t (fixed C _)))))))))
  simp only [printQuery]
  exact append (enumerate b (f:=fun x _ => chunk (d x) (u x)) (lift b r)) (fixed C _)

end ATL.Complexity.Implicit.Hard
