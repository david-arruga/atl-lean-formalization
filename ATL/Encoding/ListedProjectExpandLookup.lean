import ATL.Encoding.ListedProjectExpandSeek

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

variable {u : Nat}

def table (d : Fin q → Row k p u) := (List.finRange q).map d
def prefixRows (d : Fin q → Row k p u) (i : Fin q) := (table d).take i.val ++ [d i]

theorem splitTable (d : Fin q → Row k p u) (i : Fin q) :
    table d = prefixRows d i ++ (table d).drop (i.val+1) := by
  have lt : i.val < (table d).length := by simp [table]
  have h := List.take_append_drop i.val (table d)
  rw [List.drop_eq_getElem_cons lt] at h
  simp [prefixRows,table,List.append_assoc] at h ⊢
  exact h.symm

def searchTime (d : Fin q → Row k p u) (i : Fin q) :=
  let e := indexWidth q
  let rs := prefixRows d i
  walk e rs+(e+1)+((dir rs).length+1)

theorem lookup (d : Fin q → Row k p u) (i : Fin q) (a : Feed.Aux Word) (o : Word) :
    run (searchTime d i)
      (.borrow true,deck k p u a (dir (table d)) (push (putIndex i []) []) [] o) =
      (.next,deck k p u a (dir (table d)) [] [] (push (rowBits (d i)) o)) := by
  let v := push (putIndex i []) []
  have h : Arithmetic.number v = ((table d).take i.val).length := by
    change ATL.Complexity.IndexOrder.value v.reverse = _
    simp [v,push,ATL.Complexity.IndexOrder.index,table,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  have g : v.length = indexWidth q := by simp [v,Model.length,putIndex_length]
  have t := restoreDir ((table d).take i.val) (d i) a (dir ((table d).drop (i.val+1))) v o h
  have l : dir (table d) = dir (prefixRows d i) ++ dir ((table d).drop (i.val+1)) := by
    conv => lhs; rw [splitTable d i]
    exact List.flatMap_append
  dsimp only at t
  rw [g] at t
  rw [l]
  exact t

def reader (d : Fin q → Row k p u) (refs o : Word) : Deck Word :=
  let a := (base [] [] k p 0 q (indexWidth u) (indexWidth q)).aux
  deck k p u {a with refs := refs} (dir (table d)) [] [] o

def fee (d : Fin q → Row k p u) (i : Fin q) :=
  indexWidth q+1+(indexWidth q+1)+searchTime d i+1

theorem single (d : Fin q → Row k p u) (i : Fin q) (w o : Word) :
    run (fee d i) (.next,reader d (putIndex i [] ++ w) o) =
      (.next,reader d w (push (rowBits (d i)) o)) := by
  let s := reader d w o
  have a := index s (putIndex i []) w [] 0
  have b := reset s w (push (putIndex i []) []) 0 (indexWidth q)
  simp only [putIndex_length,List.length_nil,Nat.add_zero,Nat.zero_add] at a b
  have h : (putIndex i [] ++ w).head?.isSome = true := by
    have := indexWidth_pos q
    have len : 0 < (putIndex i [] ++ w).length := by simp only [List.length_append,putIndex_length]; omega
    generalize putIndex i [] ++ w = z at *
    cases z with
    | nil => contradiction
    | cons => rfl
  have e : step (.next,reader d (putIndex i [] ++ w) o) =
      (.index,reader d (putIndex i [] ++ w) o) := by
    change (if (putIndex i [] ++ w).head?.isSome then Mode.index else .done,_) = _
    rw [if_pos h]
    rfl
  apply more
  rw [e]
  exact join (join a b) (lookup d i s.aux o)

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
