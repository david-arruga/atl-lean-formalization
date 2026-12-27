import ATL.Complexity.MarkerWrite

/-! Choose the output fragment from the actual input tag and fixed-width atom field. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

open Classical in
noncomputable def chunk (p : Nat) (u : Word) :=
  if tagAt false false false u then leaf (Destination.decodedValue p (u.drop 3))
  else if tagAt false false true u then negBits
  else if tagAt false true false u then orBits
  else if tagAt false true true u then axBits ++ guardHead else agBits ++ guardHead

theorem leaf_eq (i : Fin p) (r : Word) :
    chunk p (putTree (InputFormula.atom (k:=1) i) r) = bits (map (.atom i)) := by
  simp only [map,show bits (ex (depth (i.val+1))) =
    negBits ++ (axBits ++ (negBits ++ bits (depth (i.val+1)))) from rfl,repeatTick (i.val+1)]
  simp [chunk,tagAt,putTree,List.drop_succ_cons,leaf,List.append_assoc]
  rw [show (false :: false :: false :: putIndex i r).drop 3 = putIndex i r from rfl,ATSCell.indexValue]

theorem printTree (f : F p) (h : Small f) (r : Word) :
    (FlatSAT.windows f.toInput r).flatMap (chunk p) = bits (map f) := by
  induction f generalizing r with
  | atom i => simp [CTL.Formula.toInput,FlatSAT.windows,leaf_eq]
  | neg g ih =>
    rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,ih h]
    have a (v : InputFormula 1 p) : chunk p (putTree (.neg v) r) = negBits := by
      simp [chunk,tagAt,putTree]
    rw [a]; rfl
  | disj g j ih jh =>
    rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih h.1,jh h.2]
    have a (v u : InputFormula 1 p) : chunk p (putTree (.disj v u) r) = orBits := by
      simp [chunk,tagAt,putTree]
    rw [a]
    change _ = orBits ++ putTree (map g).toInput (bits (map j))
    rw [glue]
  | next q g ih | always q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,ih h]
      simp only [chunk,putTree,tagAt,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
      simp
      all_goals first
        | change _ = axBits ++ (orBits ++ (negBits ++ putTree real.toInput (bits (map g))))
        | change _ = agBits ++ (orBits ++ (negBits ++ putTree real.toInput (bits (map g))))
      all_goals rw [glue]; simp [guardHead,List.append_assoc]
  | «until» => exact False.elim h

end ATL.Complexity.Marker
