import ATL.Complexity.WorkSpace

/-! Identity reduction. The transducer visits one work cell on every input,
including the empty word, and copies each bit in one tick. -/
namespace ATL.Complexity

namespace Transducer

def copy : Transducer 2 0 where
  start := 0
  halt q := q == 1
  transition _ x s :=
    match x with
    | .left => ⟨0,.right,s,.stay,none⟩
    | .bit b => ⟨0,.right,s,.stay,some b⟩
    | .right => ⟨1,.stay,s,.stay,none⟩

private theorem copy_head (w : List Bool) (t : Nat) : (copy.run w t).head = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    unfold tick
    split
    · exact ih
    · cases read w (copy.run w t).input <;> exact ih

theorem copy_space (w : List Bool) (t : Nat) : copy.space w t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [space,ih,copy_head]; rfl

theorem copy_prefix (w : List Bool) (j : Nat) (h : j ≤ w.length) :
    (copy.run w (j+1)).control = 0 ∧
    (copy.run w (j+1)).input = ⟨j+1,by omega⟩ ∧
    copy.output w (j+1) = w.take j := by
  induction j with
  | zero =>
    simp [run,initial,tick,output,copy,shift]
  | succ j ih =>
    obtain ⟨q,i,o⟩ := ih (by omega)
    rw [run,output,o,List.take_succ_eq_append_getElem h]
    simp only [tick,q,i,read_bit w j h]
    simp [copy,shift, Nat.min_eq_left (show j+1+1 ≤ w.length+1 by omega)]

theorem copy_result (w : List Bool) :
    copy.FirstHalt w (w.length+2) ∧ copy.output w (w.length+2) = w := by
  obtain ⟨q,i,o⟩ := copy_prefix w w.length (Nat.le_refl _)
  have last : copy.Halted w (w.length+2) ∧ copy.output w (w.length+2) = w := by
    unfold Halted
    rw [run,output,o]
    simp only [tick,q,i,read_right]
    simp [copy]
  refine ⟨⟨last.1,?_⟩,last.2⟩
  intro t lt
  cases t with
  | zero => exact fun h => Bool.false_ne_true h
  | succ t =>
    unfold Halted
    rw [(copy_prefix w t (by omega)).1]
    decide

end Transducer

theorem LogSpaceMap.identity : LogSpaceMap id := by
  refine ⟨2,0,Transducer.copy,1,fun w => ?_⟩
  obtain ⟨halt,out⟩ := Transducer.copy_result w
  refine ⟨_,halt,?_,out⟩
  simp only [Transducer.copy_space,Nat.one_mul]
  exact Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega

theorem LogSpaceReduces.refl (L : Language) : LogSpaceReduces L L :=
  ⟨id,LogSpaceMap.identity,fun _ => Iff.rfl⟩

end ATL.Complexity
