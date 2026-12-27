import ATL.Complexity.MarkerWide

/-! Output exactly the widened reduction in one ordered scan of the serial source. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}
namespace Single
open FixedMask
variable (k : Nat)
open Classical in
noncomputable def fragmentAt (k p : Nat) (u : Word) :=
  if tagAt false false false u then chainBits k (Destination.decodedValue p (u.drop 3))
  else if tagAt false false true u then negBits
  else if tagAt false true false u then orBits
  else if tagAt false true true u then xTag k ++ control k else gTag k ++ control k

theorem leaf_eq (i : Fin p) (r : Word) :
    fragmentAt k p (putTree (InputFormula.atom (k:=1) i) r) = text k (map (.atom i)) := by
  have a : text k (ex (depth (i.val+1))) =
      negBits ++ text k (ax (.neg (depth (i.val+1)))) := rfl
  rw [map,a,xText,show text k (.neg (depth (i.val+1))) = negBits ++ text k (depth (i.val+1)) from rfl,
    repeated]
  simp [fragmentAt,tagAt,putTree,chainBits,List.append_assoc]
  rw [show (false :: false :: false :: putIndex i r).drop 3 = putIndex i r from rfl,ATSCell.indexValue]

theorem emitTree (f : F p) (h : Small f) (r : Word) :
    (FlatSAT.windows f.toInput r).flatMap (fragmentAt k p) = text k (map f) := by
  induction f generalizing r with
  | atom i => simp [CTL.Formula.toInput,FlatSAT.windows,leaf_eq]
  | neg g ih =>
    rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,ih h]
    have a (v : InputFormula 1 p) : fragmentAt k p (putTree (.neg v) r) = negBits := by
      simp [fragmentAt,tagAt,putTree]
    rw [a]; rfl
  | disj g j ih jh =>
    rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih h.1,jh h.2]
    have a (v u : InputFormula 1 p) : fragmentAt k p (putTree (.disj v u) r) = orBits := by
      simp [fragmentAt,tagAt,putTree]
    rw [a]
    change _ = orBits ++ putTree (widen k (map g)) (text k (map j))
    rw [appendText]
  | next q g ih | always q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      rw [CTL.Formula.toInput,FlatSAT.windows,List.flatMap_cons,ih h]
      simp only [fragmentAt,putTree,tagAt,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
      simp
      all_goals rw [map]; first | rw [xText] | rw [gText]
      all_goals rw [guardText]
  | «until» => exact False.elim h
end Single

end ATL.Complexity.Marker
