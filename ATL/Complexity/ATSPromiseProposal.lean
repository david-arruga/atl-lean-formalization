import ATL.Complexity.ATSPromiseFrame
import ATL.Complexity.ATSFlagVector

/-! A listed proposal may have no destinations or repeat an address.
Read the whole list into a framed vector, preserving both multiplicity
and order. The suffix can contain further unparsed fields. -/
namespace ATL.Complexity.ATSPromise.Proposal
open Encoding Listed ATSRetained.Family ATSPrintIndex

def block {q : Nat} (xs : List (Fin q)) := xs.flatMap (Field.dest q).bits

theorem length {q : Nat} (xs : List (Fin q)) :
    (block xs).length = xs.length * indexWidth q := by
  induction xs with
  | nil => simp [block]
  | cons i xs ih =>
    unfold block at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [Field.dest,Block.index,putIndex_length]

theorem atIndex {q : Nat} (xs : List (Fin q)) (i : Fin xs.length) (w : Word) :
    (block xs ++ w).drop (i.val * indexWidth q) =
      putIndex (xs.get i) [] ++ (block (xs.drop (i.val+1)) ++ w) := by
  obtain ⟨j,h⟩ := i
  have e : block xs ++ w = block (xs.take j) ++
      (putIndex (xs.get ⟨j,h⟩) [] ++ (block (xs.drop (j+1)) ++ w)) := by
    conv =>
      lhs
      rw [← List.take_append_drop j xs,List.drop_eq_getElem_cons h]
    simp only [block,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rfl
  change (block xs ++ w).drop (j * indexWidth q) = _
  have l : (block (xs.take j)).length = j * indexWidth q := by
    rw [length,List.length_take,Nat.min_eq_left (by omega)]
  rw [e,← l,List.drop_left]

variable {X : Type} {C : Context X} {q : X → Nat}
  {xs : (x : X) → List (Fin (q x))} {w : X → Word}

theorem read (a : Num C q) (pos : ∀ x, 0 < q x)
    (h : Emit C (fun x => (Field.dest (q x)).list.bits (xs x) ++ w x)) :
    VectorOf C (A:=fun x => Fin (q x)) (fun _ i => unary i.val) xs ∧ Emit C w := by
  have g : Emit C (fun x => putHeader (xs x).length (block (xs x) ++ w x)) := by
    simpa only [Field.list,Field.count,List.append_assoc,← putHeader_append,
      List.nil_append,block] using h
  obtain ⟨n,b⟩ := Header.read g
  have z := Address.width a pos
  constructor
  · unfold VectorOf Access.sequence
    simp only [list_eq (xs _) _]
    apply enumerate n (f:=fun x i => ATSFlagScan.flags (unary ((xs x).get i).val))
    apply frame
    have d := product (index n) (lift n z)
    have t : Emit (extend n) (fun u =>
        (block (xs u.1) ++ w u.1).drop (u.2.val * indexWidth (q u.1))) :=
      suffix d (lift n b) (fun _ => false) true
    simp only [atIndex] at t
    exact (Address.read (C:=extend n) (n:=fun u => q u.1) (i:=fun u => (xs u.1).get u.2)
      (w:=fun u => block ((xs u.1).drop (u.2.val+1)) ++ w u.1) (lift n a) t).1
  · have t : Emit C (fun x => (block (xs x) ++ w x).drop ((xs x).length * indexWidth (q x))) :=
      suffix (product n z) b (fun _ => false) true
    simpa only [← length,List.drop_left] using t

end ATL.Complexity.ATSPromise.Proposal
