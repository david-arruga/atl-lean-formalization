import ATL.Complexity.RowLinks

/-! Run every labelled row using the stamped navigation controls.
Every continuing handoff is a live tick of the same decision machine. -/
namespace ATL.Complexity.IndexedRows
open Encoding RegionPass AtomSite RowLookup StackPush RegionTape DecisionLink LabelAddress
  FencedPrefix RowNavigation AtomCopies DecisionSeq

variable {m n : Nat} {M : Machine m 45} {P : Machine n 45}
  (x : GameInput) (j : Nat) (a : Fin x.atoms.val) {b : Nat}
local notation "State" => Fin x.states.val
local notation "Stack" => List (Report x.states.val)

def layer (st : Stack) (w : Word) :=
  RowTrack.tape (RowOffsets.marks x) (partialTape x j st w)

abbrev loop (P : Machine n 45) := DecisionCycle.loop (RowTrack.lift RowSample.machine) P

theorem rows (h : Here x j a) (nav : RowLinks.On M P x j a b (RowTrack.tape (RowOffsets.marks x))) (st : Stack)
    (room : st.length < x.formula.decode.nodeCount)
    (i : State) (is : List State) (w : Word) (size : is.length+1+w.length = x.states.val)
    (ord : (i :: is).map Fin.val = (List.range (is.length+1)).reverse) :
    ∃ t ≤ (is.length+1)*(sampleCost (encodeGame x).length+b+2),
      Call (loop P) (RowLookup.first x i) (layer x j st w) t true
        (address x (zero x) a) (layer x j st (labels x a (i :: is).reverse ++ w)) := by
  induction is generalizing i w with
  | nil =>
    rw [List.length_nil] at size
    have iz : i = zero x := Fin.ext (peel i [] ord).1
    subst i
    obtain ⟨t,l,p⟩ := sample x j a h (zero x) st room w (by omega)
    obtain ⟨u,k,c⟩ := nav.done st room ((x.rows (zero x)).labels[a.val] :: w)
      (by rw [List.length_cons]; omega)
    exact ⟨_,by simp only [List.length_nil]; omega,DecisionCycle.done (RowTrack.call (RowOffsets.marks x) p) c⟩
  | cons y ys ih =>
    obtain ⟨e,tail⟩ := peel i (y :: ys) ord
    rw [List.length_cons] at e size
    have low := (peel y ys tail).1
    obtain ⟨t,l,p⟩ := sample x j a h i st room w (by omega)
    let v := (x.rows i).labels[a.val] :: w
    obtain ⟨u,k,c⟩ := nav.prev st room i y (by omega) v
      (by unfold v; rw [List.length_cons]; omega)
    obtain ⟨r,g,z⟩ := ih y v (by unfold v; rw [List.length_cons]; omega) tail
    rw [List.reverse_cons,AtomCopies.labels,List.map_append,List.append_assoc,List.map_singleton,
      List.singleton_append]
    refine ⟨_,?_,DecisionCycle.again (RowTrack.call (RowOffsets.marks x) p) c z⟩
    rw [List.length_cons,Nat.succ_mul (ys.length+1)]
    omega

abbrev traverse (M : Machine m 45) (P : Machine n 45) := follow M (loop P)

theorem allRows (h : Here x j a) (nav : RowLinks.On M P x j a b (RowTrack.tape (RowOffsets.marks x))) (st : Stack)
    (room : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ b+x.states.val*(sampleCost (encodeGame x).length+b+2),
      Call (traverse M P) (RowLookup.first x (zero x)) (layer x j st []) t true
        (address x (zero x) a) (RowTrack.tape (RowOffsets.marks x)
          (store (fixed x j) (cells (RegionEval.atom x a :: st)))) := by
  have ord := order x.states.val
  have size : (List.finRange x.states.val).reverse.length = x.states.val := by simp
  cases e : (List.finRange x.states.val).reverse with
  | nil =>
    rw [e,List.length_nil] at size
    have := x.states.property
    omega
  | cons i is =>
    rw [e,List.length_cons] at size
    rw [e,← congrArg List.range size] at ord
    obtain ⟨t,l,p⟩ := nav.last st room i (by have := (peel i is ord).1; omega)
    obtain ⟨u,k,c⟩ := rows x j a h nav st room i is [] size ord
    rw [← e,List.reverse_reverse,vector,List.append_nil] at c
    rw [size] at k
    exact ⟨_,Nat.add_le_add l k,pass p c⟩

end ATL.Complexity.IndexedRows
