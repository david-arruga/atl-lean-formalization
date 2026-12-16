import ATL.Complexity.SparseArena

/-! Running offsets implement the disjoint blocks without computing
a prefix sum separately at every state. -/
namespace ATL.Complexity.SparseOffsets
open ProposalBlocks

def aligned {α : Type} (w f : α → Nat) : List α → Nat → Prop
  | [], _ => True
  | i :: is, b => f i = b ∧ aligned w f is (b+w i)

theorem transport {α β : Type} (g : α → β) (w f : β → Nat) (l : List α) (b : Nat) :
    aligned w f (l.map g) b ↔ aligned (w ∘ g) (f ∘ g) l b := by
  induction l generalizing b with
  | nil => simp [aligned]
  | cons i l ih => simp [aligned,ih]

theorem blocks {q : Nat} (w : Width q) (b : Nat) :
    aligned w (fun s => b+offset w s) (List.finRange q) b := by
  induction q generalizing b with
  | zero => exact True.intro
  | succ q ih =>
    rw [List.finRange_succ,aligned,transport]
    constructor
    · simp [offset]
    · have h : (fun s => b+offset w s) ∘ (Fin.succ : Fin q → Fin (q+1)) =
          fun i => b+w 0+offset (tail w) i := by
        funext i; simp [offset,Nat.add_assoc]
      rw [h]; exact ih (tail w) (b+w 0)

theorem paired {α : Type} (f g : α → Nat) (b : Nat) (l : List α) :
    List.zipWith (fun i t => (b+i,t)) (l.map f) (l.map g) =
      l.map (fun x => (b+f x,g x)) := by
  induction l <;> simp_all

end ATL.Complexity.SparseOffsets
