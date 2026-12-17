import ATL.Complexity.SATProfileField

/-! Create the whole zero profile from two unary size arguments.
All data and both size tracks share a head at the left guard. -/
namespace ATL.Complexity.SATProfileBuild
open SATProfileStrip SATProfileRepeat SATProfileField TrackProduct DecisionLink DecisionSeq

abbrev alphabet := size small 1
def view : View 1 small where
  put a b := @TrackProduct.pack small 1 b a
  get z := (TrackProduct.read small 1 z).swap
  law a b := by rw [unpack]; rfl

def putField := lift view SATProfileField.machine
def finish := lift view (push sep)
def machine := follow (SATProfileRepeat.machine (a := small) putField) finish
def cells (n w : Nat) := n*(w+1)
def cost (n w : Nat) := clock n (SATProfileField.cost (cells n w) w) + (2*cells n w+3)
def blocks (w : Nat) : Nat → Strip
  | 0 => []
  | n+1 => blocks w n ++ sep :: bits false w
def input (n w : Nat) := bind (ready [] w) n 0
def output (n w i : Nat) := bind (bind (frame [] [] w (code w n i)) w 0) n 0

theorem length (w n : Nat) : (blocks w n).length = cells n w := by
  induction n with
  | zero => simp [blocks,cells]
  | succ n ih =>
    simp only [blocks,List.length_append,List.length_cons,bits,List.length_replicate,ih,cells,
      Nat.succ_mul]

theorem dense (w n : Nat) : Symbol.blank ∉ blocks w n := by
  induction n <;> simp_all [blocks,bits,sep,List.mem_replicate]

theorem shape (w n : Nat) : blocks w n ++ [sep] = body w (code w n 0) := by
  rw [zero]
  have front (j : Nat) : blocks w (j+1) = sep :: (bits false w ++ blocks w j) := by
    induction j with
    | zero => simp [blocks]
    | succ j ih =>
      rw [blocks,ih,List.cons_append,List.append_assoc,← blocks,ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [front,List.cons_append,List.append_assoc,ih,List.replicate_succ,body]
    simp [field,bits]

theorem call (n w : Nat) :
    ∃ t ≤ cost n w, Call machine 0 (input n w) t true 0 (output n w 0) := by
  let f := fun j => ready (blocks w j) w
  have steps : Steps (a := small) putField f n (SATProfileField.cost (cells n w) w) := by
    intro j lt i
    obtain ⟨_,ht,p⟩ := SATProfileField.write _ (dense w j) w
    have le : cells j w ≤ cells n w := Nat.mul_le_mul_right _ (by omega)
    rw [length] at ht
    have hp : price (cells j w) w ≤ price (cells n w) w := by unfold price; omega
    have h := Nat.mul_le_mul_left (w+1) (Nat.add_le_add_left hp (2*w+9))
    exact ⟨_,by unfold SATProfileField.cost clock at ht ⊢; omega,TrackProduct.call view (arg n i) p⟩
  obtain ⟨_,ht,p⟩ := SATProfileRepeat.call _ _ _ _ steps
  have q := TrackProduct.call view (arg n 0) (SATProfileField.append _ (dense w n) w 0 sep)
  rw [length,shape] at q
  have endTape : SATProfileAppend.ready (body w (code w n 0)) = frame [] [] w (code w n 0) :=
    (SATProfileAppend.pad (.blank :: body w (code w n 0))).symm
  rw [endTape] at q
  exact ⟨_,by unfold cost; omega,pass p q⟩

end ATL.Complexity.SATProfileBuild
