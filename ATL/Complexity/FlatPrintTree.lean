import ATL.Complexity.FlatLanguage

/-! Conjunction in the original syntax. Each fold contributes
one prefix per item and one final truth over the supplied atom. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}
open ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat}

def tree (f : Tree k m) := putTree f []
def part (f : Tree k m) :=
  [false,false,true,false,true,false,false,false,true] ++ (tree f ++ [false,false,true])

theorem both_bits (f g : Tree k m) : tree (both f g) = part f ++ tree g := by
  simp only [tree,both,putTree,part,List.cons_append,List.nil_append,← putTree_append]

theorem all_bits (a : Fin m) {I : Type} (f : I → Tree k m) (xs : List I) :
    tree (allOf a (xs.map f)) = xs.flatMap (fun i => part (f i)) ++ tree (top k a) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change tree (both (f i) (allOf a (xs.map f))) = _
    rw [both_bits,ih,List.flatMap_cons,List.append_assoc]

theorem emitPart {f : (x : X) → Tree (q x) (d x)} (a : Emit C (fun x => tree (f x))) :
    Emit C (fun x => part (f x)) :=
  append (fixed C _) (append a (fixed C _))

theorem emitBoth {f g : (x : X) → Tree (q x) (d x)} (a : Emit C (fun x => tree (f x)))
    (b : Emit C (fun x => tree (g x))) : Emit C (fun x => tree (both (f x) (g x))) := by
  simp only [both_bits]
  exact append (emitPart a) b

theorem emitAtom {i : (x : X) → Fin (d x)} (a : Num C d) (s : Num C (fun x => (i x).val)) :
    Emit C (fun x => tree (.atom (i x) : Tree (q x) _)) :=
  append (fixed C [false,false,false]) (ATSPromise.Address.emit a s)

theorem neg {f : (x : X) → Tree (q x) (d x)} (a : Emit C (fun x => tree (f x))) :
    Emit C (fun x => tree (.neg (f x))) := append (fixed C [false,false,true]) a

theorem emitDisj {f g : (x : X) → Tree (q x) (d x)} (a : Emit C (fun x => tree (f x)))
    (b : Emit C (fun x => tree (g x))) : Emit C (fun x => tree (.disj (f x) (g x))) := by
  have e (x : X) : tree (.disj (f x) (g x)) =
      [false,true,false] ++ (tree (f x) ++ tree (g x)) := by
    simp only [tree,putTree,← putTree_append,List.nil_append]; rfl
  simp only [e]
  exact append (fixed C _) (append a b)

theorem emitTop {i : (x : X) → Fin (d x)} (a : Num C d) (s : Num C (fun x => (i x).val)) :
    Emit C (fun x => tree (top (q x) (i x))) := by
  have h := emitAtom (q:=q) a s
  exact emitDisj h (neg h)

theorem emitNext {f : (x : X) → Tree (q x) (d x)} {c : (x : X) → Vector Bool (q x)}
    (u : Emit C (fun x => (c x).toList)) (a : Emit C (fun x => tree (f x))) :
    Emit C (fun x => tree (.next (c x) (f x))) :=
  append (fixed C [false,true,true]) (append u a)

end ATL.Complexity.FlatSAT
