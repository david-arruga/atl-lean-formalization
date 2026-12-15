import ATL.Complexity.StrideClock

/-! Locating the false pin ignores any true clock cells still in
use. At the endpoint the original terminal tag has priority. -/
namespace ATL.Complexity.StrideBack
open FieldDirectory DecisionLink FieldCell TickPath StrideTape StrideControl

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (u : Nat) (b : Bool)

theorem returnTo (lt : p < finish d) (j : Int) (le : p ≤ j) :
    Path machine ⟨home b,j,state d s p u true⟩ ((j-p).toNat+1)
      ⟨arrived b,p+1,state d s p u false⟩ := by
  let v := state d s p u true
  have g : Path machine ⟨home b,j,v⟩ (j-p).toNat ⟨home b,p,v⟩ := by
    apply FieldMotion.descend _ _ le (by cases b <;> rfl)
    intro k l _
    have ne : (read (v k)).1.saved ≠ some false := by
      simp [v,state,tape,unpack,aux,show k ≠ p by omega]
    cases b <;> simp +decide [home,machine,ne,show (4 : Fin 10).val = 4 from rfl,
      show (5 : Fin 10).val = 5 from rfl]
  have h : Path machine ⟨home b,p,v⟩ 1 ⟨arrived b,p+1,state d s p u false⟩ := by
    apply FieldLift.write (m := .right) (by cases b <;> rfl)
    · cases b <;> simp +decide [machine,v,state,tape,unpack,aux,home,show ¬ (finish d : Int) < p by omega,save,arrived,
        show (4 : Fin 10).val = 4 from rfl,show (5 : Fin 10).val = 5 from rfl]
    · intro k ne
      simp [v,state,tape,aux,ne]
  exact join g h

theorem stamp
    (next : tag d (p+1) = if p+1 = finish d then .last else if b then .more else .plain) :
    Path machine ⟨arrived b,p+1,state d s p u false⟩ 1
      ⟨if p+1 = finish d then 9 else 8,p+1,state d s (p+1) u false⟩ := by
  have old : partialTag d p (p+1) = if p+1 = finish d then .last else .plain := by
    unfold partialTag
    by_cases h : p+1 = finish d <;> simp [h,endTag,show ¬ p+1 ≤ p by omega]
  have new : partialTag d (p+1) (p+1) = tag d (p+1) := by simp [partialTag]
  have cmd : machine.transition (arrived b) (state d s p u false (p+1)) =
      ⟨if p+1 = finish d then 9 else 8,state d s (p+1) u false (p+1),.stay⟩ := by
    cases b <;>
      simp +decide only [machine,arrived,state,tape,unpack,aux,old,new,next,label,
        show (6 : Fin 10).val = 6 from rfl,show (7 : Fin 10).val = 7 from rfl,
        if_true,if_false] <;> split <;> rfl
  have g := FieldLift.write (by cases b <;> rfl) cmd (by
    intro k ne
    simp [state,tape,aux,advance d p k ne])
  simpa only [Motion.offset,Int.add_zero] using g

end ATL.Complexity.StrideBack
