import ATL.Complexity.SATPrepare

/-! Each mark starts a uniquely delimited prefix tree. Positions address
occurrences, while equality of slices at one signature compares syntax. -/
namespace ATL.Complexity.SATIntervals
open Encoding Instructions TypeElimination OpPositions SATIndex
variable {k p : Nat}

def inspect (k p : Nat) (w : Word) (i : Nat) :=
  (readTree k p (w.drop i)).map Prod.fst

private theorem advance {w r : Word} {i : Nat} (o : Op k p)
    (h : w.drop i = put o r) : w.drop (i+(put o []).length) = r := by
  rw [← List.drop_drop,h,OpPositions.append o r,List.drop_left]

private theorem joinStarts (i : Nat) (us vs : List (Op k p)) :
    starts i (us ++ vs) = starts i us ++ starts (i+(bits us).length) vs := by
  induction us generalizing i with
  | nil => simp [starts,bits]
  | cons o os ih =>
    rw [List.cons_append,starts,ih,starts,List.cons_append,
      show bits (o :: os) = put o (bits os) from rfl,OpPositions.append o (bits os),
      List.length_append,Nat.add_assoc]

private def Reads (f : InputFormula k p) : Prop :=
  ∀ (w : Word) (i : Nat) (r : Word), w.drop i = putTree f r →
    (starts i (code f)).map (inspect k p w) = (preorder f).map some

private theorem children {a b : InputFormula k p} (ha : Reads a) (hb : Reads b)
    (w : Word) (i : Nat) (r : Word) (h : w.drop i = putTree a (putTree b r)) :
    (starts i (code a ++ code b)).map (inspect k p w) =
      (preorder a ++ preorder b).map some := by
  rw [joinStarts,List.map_append,List.map_append,ha w i _ h,
    show bits (code a) = putTree a [] from same_bits ..]
  have e : w.drop (i+(putTree a []).length) = putTree b r := by
    rw [← List.drop_drop,h,show putTree a (putTree b r) = putTree a [] ++ putTree b r by
      rw [← putTree_append,List.nil_append],List.drop_left]
  rw [hb w _ r e]

theorem occurrences (f : InputFormula k p) (w : Word) (i : Nat) (r : Word)
    (h : w.drop i = putTree f r) :
    (starts i (code f)).map (inspect k p w) = (preorder f).map some := by
  have root (g : InputFormula k p) (u : Word) (j : Nat) (v : Word)
      (e : u.drop j = putTree g v) : inspect k p u j = some g := by
    rw [inspect,e,readTree_putTree]
    rfl
  induction f generalizing i w r with
  | atom a => simp only [code,starts,List.map_cons,preorder,List.map_nil,root _ _ _ _ h]
  | neg a ha =>
    rw [code,starts,List.map_cons,preorder,List.map_cons,root _ _ _ _ h]
    exact congrArg (List.cons _) (ha w _ r (advance .neg h))
  | disj a b ha hb =>
    rw [code,starts,List.map_cons,preorder,List.map_cons,root _ _ _ _ h]
    exact congrArg (List.cons _) (children ha hb w _ r (advance .disj h))
  | next c a ha =>
    rw [code,starts,List.map_cons,preorder,List.map_cons,root _ _ _ _ h]
    exact congrArg (List.cons _) (ha w _ r (advance (.next c) h))
  | always c a ha =>
    rw [code,starts,List.map_cons,preorder,List.map_cons,root _ _ _ _ h]
    exact congrArg (List.cons _) (ha w _ r (advance (.always c) h))
  | «until» c a b ha hb =>
    rw [code,starts,List.map_cons,preorder,List.map_cons,root _ _ _ _ h]
    exact congrArg (List.cons _) (children ha hb w _ r (advance (.until c) h))

theorem preorder_at (x : FormulaInput) :
    (positions x).map (inspect x.players x.atoms (encodeFormula x)) =
      (preorder x.tree).map some := by
  apply occurrences x.tree _ _ []
  rw [SATIndex.split,List.drop_left]

def payload (f : InputFormula k p) := putTree f []

theorem payload_inj {f g : InputFormula k p} :
    payload f = payload g ↔ f = g := by simp [payload,putTree_inj]

/-- End address is exclusive. A failed parse gives an empty interval. -/
def stop (k p : Nat) (w : Word) (i : Nat) : Nat :=
  match readTree k p (w.drop i) with
  | none => i
  | some (_,r) => w.length-r.length

def slice (k p : Nat) (w : Word) (i : Nat) :=
  (w.drop i).take (stop k p w i - i)

theorem exact_slice {w : Word} {i : Nat} {f : InputFormula k p}
    (h : inspect k p w i = some f) :
    i < stop k p w i ∧ stop k p w i ≤ w.length ∧
    stop k p w i = i+(payload f).length ∧ slice k p w i = payload f := by
  obtain ⟨⟨g,r⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
  change g = f at eq
  subst g
  have split : w.drop i = payload f ++ r := by
    rw [(readTree_iff ..).mp e,payload,← putTree_append,List.nil_append]
  have len := congrArg List.length split
  rw [List.length_drop,List.length_append] at len
  have pos : 0 < (payload f).length := by
    cases f <;> simp [payload,putTree]
  have endEq : stop k p w i = i+(payload f).length := by
    simp only [stop,e]
    omega
  refine ⟨by omega,by omega,endEq,?_⟩
  rw [slice,endEq,Nat.add_sub_cancel_left,split,List.take_left]

theorem marked (x : FormulaInput) (i : Nat)
    (h : (BitTrack.read (result x i)).1 = true) :
    ∃ f ∈ preorder x.tree, inspect x.players x.atoms (encodeFormula x) i = some f ∧
      slice x.players x.atoms (encodeFormula x) i = payload f := by
  obtain ⟨j,hj,e⟩ := (SATMarks.marked_iff x i).mp h
  have eq : i = j := by omega
  subst j
  have mem := List.mem_map_of_mem (f := inspect x.players x.atoms (encodeFormula x)) hj
  rw [preorder_at] at mem
  obtain ⟨f,hf,ef⟩ := List.mem_map.mp mem
  exact ⟨f,hf,ef.symm,(exact_slice ef.symm).2.2.2⟩

theorem compare {u v : Word} {i j : Nat} {f g : InputFormula k p}
    (a : inspect k p u i = some f) (b : inspect k p v j = some g) :
    slice k p u i = slice k p v j ↔ f = g := by
  rw [(exact_slice a).2.2.2,(exact_slice b).2.2.2,payload_inj]

end ATL.Complexity.SATIntervals
