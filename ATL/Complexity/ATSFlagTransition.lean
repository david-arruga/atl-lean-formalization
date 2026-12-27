import ATL.Complexity.ATSFlagSeed

/-! Product decoding and all four positions of a transition clause.
The finite lookup includes the verifier's own local transition. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding Circular ATSVerifier ClaimGame
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {H p : X → Nat} {n a : Nat} (M : Machine n a)

theorem triplePos (n a : Nat) : 0 < tripleCount n a := by
  have q : 0 < cellCount n a := Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_pos q (Nat.mul_pos q q)

theorem cellRead {i : X → Fin (tripleCount n a)} (u : Num C (fun x => (i x).val))
    (f : Triple n a → Cell n a) :
    Num C (fun x => ((cells n a).encode (f ((triples n a).decode (i x)))).val) :=
  finite (i:=i) u (fun j => unary ((cells n a).encode (f ((triples n a).decode j))).val)

theorem transition (h : Num C H) (z : Num C p)
    {t : (x : X) → Fin (H x)} {i : (x : X) → Index (H x)} {j : X → Fin (tripleCount n a)}
    (b : Num C (fun x => (t x).val)) (u : Num C (fun x => (i x).val))
    (v : Num C (fun x => (j x).val)) :
    ClauseOf C (m:=fun x => ATSVerifier.count n a (H x) (p x))
      (fun x => stepClause M (p x) (t x,i x,(triples n a).decode (j x))) := by
  let r := fun x => (triples n a).decode (j x)
  have l := factNum h z (t:=fun x => (t x).castSucc) (i:=fun x => left (i x))
    (cell:=fun x => (r x).1) b (leftNum h (i:=i) u) (cellRead (i:=j) v Prod.fst)
  have c := factNum h z (t:=fun x => (t x).castSucc) (i:=i)
    (cell:=fun x => (r x).2.1) b u (cellRead (i:=j) v (fun y => y.2.1))
  have d := factNum h z (t:=fun x => (t x).castSucc) (i:=fun x => right (i x))
    (cell:=fun x => (r x).2.2) b (rightNum h (i:=i) u) (cellRead (i:=j) v (fun y => y.2.2))
  let update := fun y : Triple n a => M.localRule y.1 y.2.1 y.2.2
  have e := factNum h z (t:=fun x => (t x).succ) (i:=i)
    (cell:=fun x => update (r x)) (plusOne b) u (cellRead (i:=j) v update)
  unfold ClauseOf VectorOf
  simp only [stepClause,Access.sequence,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact append (frame (atom_emit l (letter C false)))
    (append (frame (atom_emit c (letter C false)))
      (append (frame (atom_emit d (letter C false))) (frame (atom_emit e (letter C true)))))

theorem stepAt (h : Num C H) (z : Num C p)
    {j : (x : X) → Fin (challenges n a (H x))} (v : Num C (fun x => (j x).val)) :
    ClauseOf C (m:=fun x => ATSVerifier.count n a (H x) (p x))
      (fun x => stepClause M (p x) ((stepCodes n a (H x)).decode (j x))) := by
  let e := fun x => (stepCodes n a (H x)).decode (j x)
  have div := product (widthNum h) (constant C (tripleCount n a))
  have pos := fun x => Nat.mul_pos (widthPos (H x)) (triplePos n a)
  have inner := remainder v div pos
  let k := fun x => (j x).val % (width (H x)*tripleCount n a)
  exact transition M h z (t:=fun x => (e x).1) (i:=fun x => (e x).2.1)
    (j:=fun x => ⟨k x % tripleCount n a,Nat.mod_lt _ (triplePos n a)⟩)
    (quotient v div pos) (quotient inner (constant C _) (fun _ => triplePos n a))
    (remainder inner (constant C _) (fun _ => triplePos n a))

end ATL.Complexity.ATSRetained.Family
