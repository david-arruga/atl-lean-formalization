import ATL.Complexity.SparsePackets

/-! The address of a variable is the first position of its entire
packet, independent of the integer that its bits denote. The extra
address at the end makes lookup total on absent names. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSRetained.Family

def slot (xs : List Word) (v : Word) : Fin (xs.length+1) :=
  ⟨xs.idxOf v,Nat.lt_succ_of_le List.idxOf_le_length⟩

def addr (xs : List Word) (a : Word) := slot xs (true :: a)
def recoverName (xs : List Word) (i : Fin (xs.length+1)) : Word := (xs[i.val]?.getD []).tail

theorem inverse {xs : List Word} {a : Word} (h : true :: a ∈ xs) :
    recoverName xs (addr xs a) = a := by
  have b := List.idxOf_lt_length_of_mem h
  simp only [recoverName,addr,slot,List.getElem?_eq_getElem b,List.getElem_idxOf,Option.getD_some,
    List.tail_cons]

def tests (xs : List Word) (v : Word) := xs.map (fun x => x != v)

theorem position (xs : List Word) (v : Word) :
    Count.amount (tests xs v) = xs.idxOf v := by
  rw [ATSCell.firstZero]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tests,List.map_cons,List.findIdx_cons,List.idxOf_cons]
    cases h : x == v <;> simp [h,bne,tests] at ih ⊢ <;> exact ih

variable {X : Type} {C : Context X} {xs : X → List Word} {v : X → Word}

theorem first (h : ArrayOf C id xs) (u : Emit C v) :
    Num C (fun i => (slot (xs i) (v i)).val) := by
  have map (ys : List Word) (w : Word) :
      tests ys w = ys.flatMap (fun x => [x != w]) := by
    induction ys <;> simp [tests] at *
    assumption
  have g : Emit C (fun i => tests (xs i) (v i)) := by
    simp only [map]
    apply each h (f:=fun i y => [y != v i])
    have e := (Guess.eqTest (current h) (lift (ATSRetained.Family.length h) u)).neg
    apply Test.toBit
    apply e.iff
    intro x
    simp
  simpa only [slot,position] using (Count.read g).2.2.1

theorem atomField (h : ArrayOf C id xs) (u : Emit C v) :
    Emit C (fun i => putIndex (slot (xs i) (v i)).succ []) :=
  Address.emit (i:=fun i => (slot (xs i) (v i)).succ)
    (plus (plus (ATSRetained.Family.length h) (constant C 1)) (constant C 1)) (plus (first h u) (constant C 1))

end ATL.Complexity.Sparse
