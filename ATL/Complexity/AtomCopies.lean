import ATL.Complexity.LabelAddress

/-! A schedule of calls at specified label addresses. It measures the
copy operations only. Moving between the addresses remains a separate
machine obligation. -/
namespace ATL.Complexity.AtomCopies
open Encoding RegionPass RegionTape StackPush LabelAddress ProgramIndex DecisionLink

variable (x : GameInput) (a : Fin x.atoms.val)
local notation "State" => Fin x.states.val
local notation "Stack" => List (Report x.states.val)

def labels (is : List State) : Word := is.map fun i => (x.rows i).labels[a.val]

inductive Copies : List State → Tape 21 → Nat → Tape 21 → Prop
  | nil (s) : Copies [] s 0 s
  | cons {i : State} {is : List State} {s v w : Tape 21} {t u : Nat}
      (copy : Call CopyLabel.machine (address x i a) s t true (address x i a) v)
      (rest : Copies is v u w) : Copies (i :: is) s (t+u) w

def budget (st : Stack) :=
  2*(x.states.val+1+(cells st).length)+2*(encodeGame x).length+13

theorem schedule (st : Stack) (is : List State) (w : Word)
    (room : is.length+w.length ≤ x.states.val) :
    ∃ t ≤ is.length*budget x st, Copies x a is
      (store (result x) (partialStack w st)) t
      (store (result x) (partialStack (labels x a is.reverse ++ w) st)) := by
  induction is generalizing w with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons i is ih =>
    rw [List.length_cons] at room
    let b := (x.rows i).labels[a.val]
    obtain ⟨lt,e⟩ := source x i a
    have c := CopyLabel.copy x _ _ _ lt e (partialDense w st)
    obtain ⟨u,le,g⟩ := ih (b :: w) (by simp only [List.length_cons]; omega)
    rw [List.reverse_cons,labels,List.map_append,List.append_assoc,List.map_singleton,
      List.singleton_append]
    refine ⟨_,?_,.cons c g⟩
    rw [List.length_cons,Nat.succ_mul is.length]
    have h : (partialStack w st).length = w.length+1+(cells st).length := by
      simp [partialStack,TapeView.raw]; omega
    unfold budget at *
    omega

theorem vector : labels x a (List.finRange x.states.val) = (RegionEval.atom x a).bits.toList := by
  apply List.ext_getElem
  · simp [labels]
  · intro j h k
    simp [labels,List.getElem_finRange,RegionEval.atom]

theorem assemble (st : Stack) :
    let start := store (result x) (partialStack [] st)
    Call (StackPush.machine sep) (-3) (layout x st) (2*(cells st).length+3) true (-3) start ∧
    ∃ t ≤ x.states.val*budget x st, Copies x a (List.finRange x.states.val).reverse
      start t (layout x (RegionEval.atom x a :: st)) := by
  refine ⟨StackPush.call _ _ _ (StackTravel.indexed x) (CellSweep.dense st),?_⟩
  have z := schedule x a st (List.finRange x.states.val).reverse [] (by simp)
  rw [List.length_reverse,List.length_finRange,List.reverse_reverse,vector,List.append_nil] at z
  exact z

end ATL.Complexity.AtomCopies
