import ATL.Encoding.RelationSeedColumns

namespace ATL.Encoding.Listed.Relation.VM.Seed
open Forward RelationCheck
variable {q r p : Nat} (X : Table q p) (Y : Table r p)

theorem join {x y z : Local.State PC} {t u : Nat}
    (a : Local.run prog t x = y) (b : Local.run prog u y = z) :
    Local.run prog (t+u) x = z := by rw [Local.add,a,b]

def resetTime (r p : Nat) := (r*p+1)+(r+1)+1
def rowTime (r p : Nat) := r*cellTime p + resetTime r p + slide p + 1

theorem resetY (n a : Nat) (l : Word) (ys : List (Fin r)) (x y o : Word) :
    Local.run prog (resetTime ys.length p)
      (st .col ⟨n,0,a,ys.length,l,(fields Y ys).reverse⟩ p x y o) =
    st (.advance false) ⟨n,ys.length,a,0,l,[]⟩ p x (fields Y ys ++ y) o := by
  let f : Frame := ⟨n,0,a,0,l,[]⟩
  have g := rewindY {f with j := ys.length} p x y o (fields Y ys).reverse
  rw [List.reverse_reverse,List.length_reverse,widthAll] at g
  have h := countY f p x (fields Y ys ++ y) o 0 ys.length
  rw [Nat.zero_add] at h
  rw [resetTime,Local.run]
  exact join g h

theorem row (n a : Nat) (l : Word) (i : Fin q) (ys : List (Fin r)) (x y o : Word) :
    Local.run prog (rowTime ys.length p)
      (st .row ⟨n+1,ys.length,a,0,l,[]⟩ p (field X i ++ x) (fields Y ys ++ y) o) =
    st .row ⟨n,ys.length,a+1,0,(field X i).reverse ++ l,[]⟩
      p x (fields Y ys ++ y) ((strip X Y i ys).reverse ++ o) := by
  let f : Frame := ⟨n,ys.length,a+1,0,l,[]⟩
  have g := columns X Y f i ys x y o
  simp only [f,List.append_nil,Nat.zero_add] at g
  have h := resetY Y n (a+1) l ys (field X i ++ x) y ((strip X Y i ys).reverse ++ o)
  have e := rowStep f x (fields Y ys ++ y) ((strip X Y i ys).reverse ++ o) (field X i)
  rw [width] at e
  rw [rowTime,Local.run]
  exact join (join g h) e

def body (xs : List (Fin q)) (ys : List (Fin r)) := xs.flatMap fun i => strip X Y i ys

theorem rows (a : Nat) (l : Word) (xs : List (Fin q)) (ys : List (Fin r)) (x y o : Word) :
    Local.run prog (xs.length*rowTime ys.length p)
      (st .row ⟨xs.length,ys.length,a,0,l,[]⟩ p (fields X xs ++ x) (fields Y ys ++ y) o) =
    st .row ⟨0,ys.length,a+xs.length,0,(fields X xs).reverse ++ l,[]⟩
      p x (fields Y ys ++ y) ((body X Y xs ys).reverse ++ o) := by
  induction xs generalizing a l o with
  | nil => simp [fields,body]; rfl
  | cons i xs ih =>
    have g := row X Y xs.length a l i ys (fields X xs ++ x) y o
    have h := ih (a+1) ((field X i).reverse ++ l) ((strip X Y i ys).reverse ++ o)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [body,fields,List.flatMap_cons,List.reverse_append,List.append_assoc,
      show a+(xs.length+1) = a+1+xs.length by omega] at g h ⊢
    exact join g h

theorem body_eq :
    body X Y (List.finRange q) (List.finRange r) = emitAll Empty.elim (seed X Y) := by
  simp only [body,strip,emitAll,seed,pairs,List.flatMap_map,List.flatMap_assoc]
  rfl

end ATL.Encoding.Listed.Relation.VM.Seed
