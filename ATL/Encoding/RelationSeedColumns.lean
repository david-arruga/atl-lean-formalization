import ATL.Encoding.RelationSeedMove
import ATL.Encoding.ArrivalLocalSegment

namespace ATL.Encoding.Listed.Relation.VM.Seed
open Forward RelationCheck

variable {q r p : Nat} (X : Table q p) (Y : Table r p)

def field (i : Fin q) := (List.finRange p).map (X.bit i)
def fields (xs : List (Fin q)) := xs.flatMap (field X)
def tile (i : Fin q) (j : Fin r) := (init X Y (i,j)).bits Empty.elim ++ emit
def strip (i : Fin q) (ys : List (Fin r)) := ys.flatMap (tile X Y i)

@[simp] theorem width (i : Fin q) : (field X i).length = p := by simp [field]

@[simp] theorem widthAll (xs : List (Fin q)) : (fields X xs).length = xs.length*p := by
  simp [fields,List.length_flatMap,List.map_const',List.sum_replicate_nat]

def cellTime (p : Nat) := (30*p+9+1)+slide p+1

theorem emitCell (f : Frame) (i : Fin q) (j : Fin r) (x y o : Word) :
    Local.run prog (30*p+9)
      (st (.cell .read) f p (field X i ++ x) (field Y j ++ y) o) =
    st (.cell .done) f p (field X i ++ x) (field Y j ++ y) ((tile X Y i j).reverse ++ o) := by
  have g := Local.segment _ prog _ (link f)
    (LabelWriter.first (X.bit i) (Y.bit j) (List.finRange p) x y o)
  simp only [LabelWriter.start,LabelWriter.finish,List.length_finRange] at g
  exact g

theorem one (f : Frame) (i : Fin q) (j : Fin r) (x y o : Word) :
    Local.run prog (cellTime p)
      (st .col {f with r := f.r+1} p (field X i ++ x) (field Y j ++ y) o) =
    st .col {f with j := f.j+1,h := (field Y j).reverse ++ f.h}
      p (field X i ++ x) y ((tile X Y i j).reverse ++ o) := by
  let c := {f with j := f.j+1}
  have a := emitCell X Y c i j x y o
  have b := columnStep c (field X i ++ x) y ((tile X Y i j).reverse ++ o) (field Y j)
  rw [width] at b
  rw [cellTime,Local.run,Local.add,Local.add prog (30*p+9) 1]
  exact (congrArg (fun z => Local.run prog (slide p) (Local.run prog 1 z)) a).trans b

theorem columns (f : Frame) (i : Fin q) (ys : List (Fin r)) (x y o : Word) :
    Local.run prog (ys.length*cellTime p)
      (st .col {f with r := ys.length} p (field X i ++ x) (fields Y ys ++ y) o) =
    st .col {f with r := 0,j := f.j+ys.length,h := (fields Y ys).reverse ++ f.h}
      p (field X i ++ x) y ((strip X Y i ys).reverse ++ o) := by
  induction ys generalizing f o with
  | nil => simp [fields,strip]; rfl
  | cons j ys ih =>
    let g := {f with r := ys.length,j := f.j+1,h := (field Y j).reverse ++ f.h}
    have a := one X Y {f with r := ys.length} i j x (fields Y ys ++ y) o
    have b := ih g ((tile X Y i j).reverse ++ o)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,Local.add]
    simp only [strip,fields,List.flatMap_cons,List.reverse_append,List.append_assoc,g,
      show f.j+(ys.length+1) = f.j+1+ys.length by omega] at a b ⊢
    exact (congrArg (Local.run prog (ys.length*cellTime p)) a).trans b

end ATL.Encoding.Listed.Relation.VM.Seed
