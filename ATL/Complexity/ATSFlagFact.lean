import ATL.Complexity.ATSFlagQuotient

/-! Address arithmetic for the circular tableau, including wraparound
at both ends. The cell numbering is the fixed verifier's numbering. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding Circular ATSVerifier ClaimGame
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {H p : X → Nat} {n a : Nat}

theorem plusOne {f : X → Nat} (h : Num C f) : Num C (fun x => f x+1) :=
  plus h (constant C 1)

theorem widthNum (h : Num C H) : Num C (fun x => width (H x)) :=
  product (constant C 4) (plusOne h)

theorem widthPos (H : Nat) : 0 < width H := by unfold width; omega

theorem countNum (n a : Nat) (h : Num C H) (z : Num C p) :
    Num C (fun x => ATSVerifier.count n a (H x) (p x)) :=
  plus (plusOne z) (product (plusOne h) (product (widthNum h) (constant C (cellCount n a))))

theorem leftNum (h : Num C H) {i : (x : X) → Index (H x)}
    (u : Num C (fun x => (i x).val)) : Num C (fun x => (left (i x)).val) := by
  have eq (x : X) : (left (i x)).val =
      (if ((i x).val == 0) then width (H x)-1 else (i x).val-1) := by
    simp [left_val]
  simp only [eq]
  exact select (equal u (constant C 0)) (sub (widthNum h) (constant C 1)) (sub u (constant C 1))

theorem rightNum (h : Num C H) {i : (x : X) → Index (H x)}
    (u : Num C (fun x => (i x).val)) : Num C (fun x => (right (i x)).val) := by
  have eq (x : X) : (right (i x)).val =
      (if ((i x).val+1 == width (H x)) then 0 else (i x).val+1) := by
    simp [right_val]
  simp only [eq]
  exact select (equal (plusOne u) (widthNum h)) (constant C 0) (plusOne u)

theorem factNum (h : Num C H) (z : Num C p)
    {t : (x : X) → Fin (H x+1)} {i : (x : X) → Index (H x)} {cell : X → Cell n a}
    (b : Num C (fun x => (t x).val)) (u : Num C (fun x => (i x).val))
    (v : Num C (fun x => ((cells n a).encode (cell x)).val)) :
    Num C (fun x => (fact (p x) (t x) (i x) (cell x)).val) :=
  plus (plusOne z) (plus (product (product (widthNum h) (constant C (cellCount n a))) b)
    (plus (product (constant C (cellCount n a)) u) v))

theorem twoLits {m : X → Nat} {l r : (x : X) → ATSClauses.CNF.Lit (m x)}
    (u : Emit C (fun x => lit (l x))) (v : Emit C (fun x => lit (r x))) :
    ClauseOf C (m:=m) (fun x => [l x,r x]) := by
  unfold ClauseOf VectorOf
  simp only [Access.sequence,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact append (frame u) (frame v)

end ATL.Complexity.ATSRetained.Family
