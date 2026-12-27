import ATL.Complexity.ATSFlagPacket

/-! Framed arrays, arbitrary concatenation and bounded enumeration.
The list operation on the right is implemented by the loop machine. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding ATSFlagScan Access
variable {X A : Type} {C : Context X} {xs ys : X → List A} {code : A → Word}
  {n : X → Nat}

theorem seq_append (code : A → Word) (xs ys : List A) :
    sequence code (xs ++ ys) = sequence code xs ++ sequence code ys :=
  List.flatMap_append

theorem join (a : ArrayOf C code xs) (b : ArrayOf C code ys) :
    ArrayOf C code (fun x => xs x ++ ys x) := by
  simpa only [ArrayOf,seq_append] using append a b

theorem one {u : X → A} (h : Emit C (fun x => code (u x))) :
    ArrayOf C code (fun x => [u x]) := by
  simpa only [ArrayOf,sequence,List.flatMap_singleton] using frame h

theorem cons {u : X → A} (h : Emit C (fun x => code (u x))) (a : ArrayOf C code xs) :
    ArrayOf C code (fun x => u x :: xs x) :=
  join (one h) a

theorem enumerate (h : Num C n) {f : (x : X) → Fin (n x) → Word}
    (a : Emit (extend h) (fun t => f t.1 t.2)) :
    Emit C (fun x => (List.finRange (n x)).flatMap (f x)) :=
  range h (f:=fun t => f t.1 t.2) a

theorem tabulate (h : Num C n) {f : (x : X) → Fin (n x) → A}
    (a : Emit (extend h) (fun t => code (f t.1 t.2))) :
    ArrayOf C code (fun x => (List.finRange (n x)).map (f x)) := by
  unfold ArrayOf sequence
  simp only [List.flatMap_map]
  exact enumerate h (f:=fun x i => flags (code (f x i))) (frame a)

theorem flatten (h : Num C n) {f : (x : X) → Fin (n x) → List A}
    (a : ArrayOf (extend h) code (fun t => f t.1 t.2)) :
    ArrayOf C code (fun x => (List.finRange (n x)).flatMap (f x)) := by
  unfold ArrayOf sequence
  simp only [List.flatMap_assoc]
  exact enumerate h (f:=fun x i => sequence code (f x i)) a

theorem list_eq (xs : List A) (f : A → Word) :
    xs.flatMap f = (List.finRange xs.length).flatMap (fun i => f (xs.get i)) := by
  have eq : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp
  conv => lhs; rw [← eq,List.flatMap_map]

theorem each (h : ArrayOf C code xs) {f : X → A → Word}
    (a : Emit (extend (length h)) (fun t => f t.1 ((xs t.1).get t.2))) :
    Emit C (fun x => (xs x).flatMap (f x)) := by
  simp only [list_eq (xs _) (f _)]
  exact enumerate (length h) (f:=fun x i => f x ((xs x).get i)) a

theorem current (h : ArrayOf C code xs) :
    Emit (extend (length h)) (fun t => code ((xs t.1).get t.2)) :=
  get (xs:=fun t => xs t.1) (code:=code) (lift (length h) h) (index (length h)) (fun t => t.2.isLt)

end ATL.Complexity.ATSRetained.Family
