import ATL.Encoding.ListedRadixExpand

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

variable {k p q : Nat}

structure Entry where
  radix : Positive
  visits : Nat
  log : Log

def inspect (read : Read k p q) (i : Fin k) : Entry :=
  let v := read i
  let m := measure v.1.2.val
  ⟨⟨m.1,by simp only [m,measure_eq]; exact v.1.2.property⟩,m.2,v.2⟩

structure Batch where
  product : Path.Built
  prefixBits : Word
  visits : Nat
  log : Log
  alternatives : Nat
  headerBits : Nat
  deriving Repr, DecidableEq

def empty : Batch := ⟨⟨[[]],1,0,0⟩,[],0,[],0,0⟩

def extend (a : Entry) (b : Batch) : Batch :=
  let n := a.radix.val
  let d := down b.product.items n ([],0)
  let h := header n b.prefixBits
  ⟨⟨d.1.1,b.product.cells+d.1.2,b.product.actions+d.1.2,b.product.levels+1⟩,
    h.1,a.visits+b.visits,a.log ++ b.log,b.alternatives+d.2,b.headerBits+h.2⟩

/-- Only the numeric cursor changes. The same reader is used at every
level. The list of entries in cursor_eq is a proof device. -/
def cursor (read : Read k p q) : (n i : Nat) → i+n ≤ k → Batch
  | 0, _, _ => empty
  | n+1, i, h =>
    let a := inspect read ⟨i,by omega⟩
    let tail := cursor read n (i+1) (by omega)
    extend a tail

def offset (i n : Nat) (h : i+n ≤ k) (j : Fin n) : Fin k := ⟨i+j.val,by omega⟩

theorem cursor_eq (read : Read k p q) (n i : Nat) (h : i+n ≤ k) :
    cursor read n i h =
      ((List.finRange n).map fun j => inspect read (offset i n h j)).foldr extend empty := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [cursor,ih,List.finRange_succ,List.map_cons,List.foldr_cons,List.map_map]
    congr 3
    funext j
    simp only [Function.comp_apply]
    apply congrArg (inspect read)
    apply Fin.ext
    simp only [offset,Fin.val_succ]
    omega

def prepare (read : Read k p q) := cursor read k 0 (by omega)

theorem prepare_eq (read : Read k p q) :
    prepare read = ((List.finRange k).map (inspect read)).foldr extend empty := by
  rw [prepare,cursor_eq]
  have e (j : Fin k) : offset 0 k (k := k) (by omega) j = j := by
    apply Fin.ext
    simp [offset]
  simp only [e]

end ATL.Encoding.Listed.Wire.Pull.Radix
