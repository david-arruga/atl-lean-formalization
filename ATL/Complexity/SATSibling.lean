import ATL.Complexity.SATMembership

/-! The exclusive end of the left operand is the marked start of
the right operand, including after arbitrary nested temporal masks. -/
namespace ATL.Complexity.SATSibling
open Encoding Instructions SATSite SATIntervals

variable {x : FormulaInput} {i : Nat}
local notation "F" => InputFormula x.players x.atoms


theorem following (f g : F) (r : Word) (m : Mark x i)
    (e : (encodeFormula x).drop i = putTree f (putTree g r)) :
    At x (i+(payload f).length) g := by
  have move {j : Nat} (o : Op x.players x.atoms) (u : F) (v : Word)
      (h : Mark x j) (eq : (encodeFormula x).drop j = put o (putTree u v)) :
      Mark x (j+(put o []).length) ∧ (encodeFormula x).drop (j+(put o []).length) = putTree u v :=
    ⟨(child (o := o) (f := u) (r := v) h eq).1.2.1,by
      rw [← List.drop_drop,eq,OpPositions.append o (putTree u v),List.drop_left]⟩
  induction f generalizing i g r with
  | atom a => exact (child (o := .atom a) (f := g) (r := r) m e).2
  | neg a ih =>
    obtain ⟨hit,t⟩ := move (.neg : Op x.players x.atoms) a (putTree g r) m e
    change At x (i+(put (.neg : Op x.players x.atoms) (putTree a [])).length) g
    rw [OpPositions.append (.neg : Op x.players x.atoms) (putTree a []),List.length_append,← Nat.add_assoc]
    exact ih g r hit t
  | next c a ih =>
    obtain ⟨hit,t⟩ := move (.next c : Op x.players x.atoms) a (putTree g r) m e
    change At x (i+(put (.next c : Op x.players x.atoms) (putTree a [])).length) g
    rw [OpPositions.append (.next c : Op x.players x.atoms) (putTree a []),List.length_append,← Nat.add_assoc]
    exact ih g r hit t
  | always c a ih =>
    obtain ⟨hit,t⟩ := move (.always c : Op x.players x.atoms) a (putTree g r) m e
    change At x (i+(put (.always c : Op x.players x.atoms) (putTree a [])).length) g
    rw [OpPositions.append (.always c : Op x.players x.atoms) (putTree a []),List.length_append,← Nat.add_assoc]
    exact ih g r hit t
  | disj a b ha hb =>
    obtain ⟨hit,t⟩ := move (.disj : Op x.players x.atoms) a (putTree b (putTree g r)) m e
    have u := ha b (putTree g r) hit t
    change At x (i+(put (.disj : Op x.players x.atoms) (putTree a (putTree b []))).length) g
    rw [OpPositions.append (.disj : Op x.players x.atoms) (putTree a (putTree b [])),List.length_append,← Nat.add_assoc,
      show putTree a (putTree b []) = payload a ++ payload b by
        rw [payload,payload,← putTree_append,List.nil_append],List.length_append,← Nat.add_assoc]
    apply hb g r u.1
    rw [← List.drop_drop,t,show putTree a (putTree b (putTree g r)) =
        payload a ++ putTree b (putTree g r) by rw [payload,← putTree_append,List.nil_append],
        List.drop_left]
  | «until» c a b ha hb =>
    obtain ⟨hit,t⟩ := move (.until c : Op x.players x.atoms) a (putTree b (putTree g r)) m e
    have u := ha b (putTree g r) hit t
    change At x (i+(put (.until c : Op x.players x.atoms) (putTree a (putTree b []))).length) g
    rw [OpPositions.append (.until c : Op x.players x.atoms) (putTree a (putTree b [])),List.length_append,← Nat.add_assoc,
      show putTree a (putTree b []) = payload a ++ payload b by
        rw [payload,payload,← putTree_append,List.nil_append],List.length_append,← Nat.add_assoc]
    apply hb g r u.1
    rw [← List.drop_drop,t,show putTree a (putTree b (putTree g r)) =
        payload a ++ putTree b (putTree g r) by rw [payload,← putTree_append,List.nil_append],
        List.drop_left]

theorem pair {f g : F} {o : Op x.players x.atoms} {r : Word} (m : Mark x i)
    (e : (encodeFormula x).drop i = put o (putTree f (putTree g r))) :
    let j := i+(put o []).length
    Gap x i j ∧ At x j f ∧ At x (SATLocate.endpoint x j) g := by
  obtain ⟨gap,u⟩ := child (o := o) (f := f) (r := putTree g r) m e
  have d : (encodeFormula x).drop (i+(put o []).length) = putTree f (putTree g r) := by
    rw [← List.drop_drop,e,OpPositions.append o (putTree f (putTree g r)),List.drop_left]
  have eq := exact_slice (f := f) (k := x.players) (p := x.atoms) (w := encodeFormula x)
    (i := i+(put o []).length) (by rw [inspect,d,readTree_putTree]; rfl)
  exact ⟨gap,u,by rw [SATLocate.endpoint,eq.2.2.1]; exact following f g r u.1 d⟩

end ATL.Complexity.SATSibling
