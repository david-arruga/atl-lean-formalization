import ATL.Complexity.ExecutionCriterion

/-! Navigation contracts for a descending pass. Calls must work with
the actual tag fence and the partially constructed result vector. -/
namespace ATL.Complexity.RowNavigation
open Encoding RegionPass AtomSite RowLookup StackPush RegionTape DecisionLink LabelAddress
  FencedPrefix

variable {m n : Nat} (M : Machine m 21) (P : Machine n 21)
  (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (b : Nat)
local notation "State" => Fin x.states.val
local notation "Stack" => List (Report x.states.val)

def partialTape (st : Stack) (w : Word) := store (fixed x j) (partialStack w st)

structure Links : Prop where
  last : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ i : State, i.val+1 = x.states.val →
    ∃ t ≤ b, Call M (RowLookup.first x (zero x)) (partialTape x j st []) t true
      (RowLookup.first x i) (partialTape x j st [])
  prev : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ (i l : State), l.val+1 = i.val → ∀ w : Word, i.val+w.length = x.states.val →
    ∃ t ≤ b, Call P (address x i a) (partialTape x j st w) t true
      (RowLookup.first x l) (partialTape x j st w)
  done : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ w : Word, w.length = x.states.val →
    ∃ t ≤ b, Call P (address x (zero x) a) (partialTape x j st w) t false
      (address x (zero x) a) (partialTape x j st w)

def sampleCost (N : Nat) := (N+1)*(4*N+7)+4*N+2*(N+1+N*(N+1))+15

theorem sample (h : Here x j a) (i : State) (st : Stack)
    (room : st.length < x.formula.decode.nodeCount) (w : Word) (le : w.length ≤ x.states.val) :
    ∃ t ≤ sampleCost (encodeGame x).length,
      Call RowSample.machine (RowLookup.first x i) (partialTape x j st w) t true
        (address x i a) (partialTape x j st ((x.rows i).labels[a.val] :: w)) := by
  have y := RowSample.call x j a i h _ (partialDense w st)
  have f := footprint x st (Nat.le_of_lt room)
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have p := RowSample.bound x j a i h (partialStack w st).length
  have e : (partialStack w st).length = w.length+1+(cells st).length := by
    simp [partialStack,TapeView.raw]; omega
  exact ⟨_,by unfold sampleCost; omega,y⟩

theorem order (q : Nat) : (List.finRange q).reverse.map Fin.val = (List.range q).reverse := by
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i l u
    simp [List.getElem_finRange]

theorem peel {q : Nat} (i : Fin q) (is : List (Fin q))
    (h : (i :: is).map Fin.val = (List.range (is.length+1)).reverse) :
    i.val = is.length ∧ is.map Fin.val = (List.range is.length).reverse := by
  simpa only [List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.map_cons,List.cons.injEq] using h

end ATL.Complexity.RowNavigation
