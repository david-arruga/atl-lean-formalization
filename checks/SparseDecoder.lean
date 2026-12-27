import ATL.Complexity.SparseRuns

/-! Literal byte strings, independent of the mathematical encoder.
Two players. The first test tree is X over the first player only.
The second tree is the implication from falsity to name two. -/
namespace ATL.Complexity.Sparse.Reader.Diagnostic
open Encoding Block.Paper

def head2 : Word := [true,true,false]
def one : Word := [true,true,false]
def two : Word := [true,true,true,true,false]
def bot : Word := [true,false,false]
def arr : Word := [true,false,true,false,true,true,true,false,false]
def nx : Word := [true,false,true,false,true,true,true,true,true,true,true,false,false]

def nextMask (v : Word) : Bool :=
  match read 2 v with
  | some (.next _ (.atom 0)) => true
  | _ => false

def imp (v : Word) : Bool :=
  match read 2 v with
  | some (.imp .bot (.atom 2)) => true
  | _ => false

#guard nextMask (head2 ++ nx ++ one)
#guard imp (head2 ++ arr ++ bot ++ two)
#guard (read 2 (head2 ++ one)).isSome
#guard (read 2 (head2 ++ bot)).isSome
#guard (read 1 (head2 ++ one)).isNone
#guard (read 2 []).isNone
#guard (read 2 head2).isNone
#guard (read 2 (head2 ++ nx)).isNone
#guard (read 2 (head2 ++ one ++ one)).isNone
#guard (read 2 (head2 ++ one ++ [false])).isNone
#guard (read 2 (head2 ++ one ++ [true])).isNone
#guard (read 2 (head2 ++ arr ++ bot)).isNone
#guard (read 2 (head2 ++ nx.dropLast.dropLast.dropLast ++ [false] ++ one)).isNone
#guard (read 2 (head2 ++ [true,true])).isNone

example {k : Nat} (pos : 0 < k) (v : Word) :
    read k (translate v) = (read k v).map target := domain pos v

example {k : Nat} (f : Tree k) (b : Bool) (v : Word) :
    read k (inputWord f ++ b::v) = none := trailing f b v

end ATL.Complexity.Sparse.Reader.Diagnostic
