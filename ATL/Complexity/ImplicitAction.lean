import ATL.Complexity.ImplicitMatches

/-! A physical leaf test needs a player index, that player's
menu count, a comparison constant, the mask bit and the two
witnesses. Even an out-of-range constant is evaluated literally. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding Guarded ATSPromise ATSRetained.Family
variable {X : Type} {C : Context X} {k : X → Nat} {d : (x : X) → Menus (k x)}
  {i : (x : X) → Fin (k x)} {z y : X → Word} {c : (x : X) → Fin (k x) → Bool}
  {t : X → Nat}

theorem position (a : Emit C z) (n : Num C (fun x => (i x).val))
    (l : Num C (fun x => (d x (i x)).val)) :
    Num C (fun x => (profile (d x) (z x) (i x)).val) := by
  have b := Guess.read a n
  have g (x : X) : (profile (d x) (z x) (i x)).val =
      if decide (Guess.value (z x) (i x).val < (d x (i x)).val)
      then Guess.value (z x) (i x).val else 0 := by
    unfold profile action
    dsimp only
    split <;> simp_all only [decide_true,decide_false,Bool.false_eq_true,if_false,if_true]
  simp only [g]
  exact select (lt b l) b (constant C 0)

theorem compare (a : Emit C z) (b : Emit C y) (n : Num C (fun x => (i x).val))
    (l : Num C (fun x => (d x (i x)).val)) (m : Bit C (fun x => c x (i x))) (h : Num C t) :
    Bit C (fun x => (Guard.atom (i x) (t x)).eval
      (values (merge (c x) (profile (d x) (z x)) (profile (d x) (y x))))) := by
  have u := position (i:=i) (d:=d) a n l
  have v := position (i:=i) (d:=d) b n l
  have e (x : X) : values (merge (c x) (profile (d x) (z x)) (profile (d x) (y x))) (i x) =
      if c x (i x) then (profile (d x) (z x) (i x)).val
      else (profile (d x) (y x) (i x)).val := by
    cases t : c x (i x) <;> simp [values,merge,t]
  simp only [Guard.eval,e]
  exact equal (select m u v) h

end ATL.Complexity.Implicit.Upper
