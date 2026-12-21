import ATL.Encoding.RelationNestX

/-! Compare the exact generated program with the existing semantic
circuit. In the reverse direction the physical width is still r. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script
open Gather (push)

variable {q r p t : Nat}

def erase (xs : List (List (Fin p))) := xs.map (List.map Fin.val)

theorem agree (rev : Bool) (f : Fin p → Fin t → Key q r)
    (h : ∀ i j, (Expr.read (f i j)).bits addr = Framed.addrBits rev r i.val j.val)
    (xs : List (List (Fin p))) (ys : List (List (Fin t))) :
    (VM.test f xs ys).bits addr = bits rev r (erase xs) (erase ys) := by
  simp only [VM.test,fold_eq,bits,yBits,vBits,uBits,foldBits,erase,List.flatMap_map,
    List.length_map,readAt,h]

theorem direct (xs : List (List (Fin q))) (ys : List (List (Fin r))) :
    (VM.test Prod.mk xs ys).bits addr = bits false r (erase xs) (erase ys) := by
  apply agree
  intro i j
  rw [Expr.bits,rowMajor]
  rfl

theorem transposed (xs : List (List (Fin q))) (ys : List (List (Fin r))) :
    (VM.test (fun j i => (i,j)) ys xs).bits addr = bits true r (erase ys) (erase xs) := by
  apply agree
  intro j i
  rw [Expr.bits,rowMajor]
  rfl

def frame (xs : List (List (Fin p))) (ys : List (List (Fin t))) (w : Nat) (l h o : Word) :=
  Framed.ready {} (Rows.record xs ++ l) (Rows.record ys ++ h) w o

theorem run (rev : Bool) (xs : List (List (Fin p))) (ys : List (List (Fin t)))
    (w : Nat) (l h o : Word) :
    Runs (writer rev) (frame xs ys w l h o)
      (frame xs ys w l h (push (bits rev w (erase xs) (erase ys)) o))
      (time rev w (erase xs) (erase ys)) := by
  simp only [frame,Rows.record,Gather.encoded,List.append_assoc,List.singleton_append]
  exact xRun rev l h w (erase ys) o (erase xs)

variable (xs : List (List (Fin q))) (ys : List (List (Fin r))) (l h o : Word)

theorem forward :
    Runs (writer false) (frame xs ys r l h o)
      (frame xs ys r l h (push ((VM.test Prod.mk xs ys).bits addr) o))
      (time false r (erase xs) (erase ys)) := by
  rw [direct]
  exact run ..

theorem reverse :
    Runs (writer true) (frame ys xs r l h o)
      (frame ys xs r l h (push ((VM.test (fun j i => (i,j)) ys xs).bits addr) o))
      (time true r (erase ys) (erase xs)) := by
  rw [transposed]
  exact run ..

end ATL.Encoding.Listed.Relation.VM.Nest
