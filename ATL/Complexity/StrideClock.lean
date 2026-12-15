import ATL.Complexity.StrideControl

/-! A nonterminal round grows the clock by one. At the marker the
control clears the entire used prefix before returning to the pin. -/
namespace ATL.Complexity.StrideClock
open FieldDirectory DecisionLink FieldCell TickPath StrideTape StrideControl

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (u : Nat)

theorem elsewhere (j : Int) (ne : j ≠ tip d u) :
    state d s p (u+1) true j = state d s p u true j := by
  unfold tip at ne
  simp only [state,tape,aux]
  have h : (j ≤ (finish d : Int)+(↑(u+1 : Nat) : Int)) ↔ j ≤ (finish d : Int)+u := by omega
  simp only [h]

theorem grow (lt : p < finish d) (h : u+1 < d.width) :
    Path machine ⟨2,tip d u,state d s p u true⟩ 1
      ⟨4,tip d u-1,state d s p (u+1) true⟩ := by
  apply FieldLift.write (m := .left) rfl
  · have ne : tip d u ≠ StrideTape.limit d := by unfold tip StrideTape.limit; omega
    simp +decide [machine,state,tape,aux,save,unpack,ne,show tip d u ≠ p by unfold tip; omega,
      show finish d < tip d u by unfold tip; omega,
      show ¬ tip d u ≤ (finish d : Int)+u by unfold tip; omega,
      show tip d u ≤ (finish d : Int)+(↑u + 1) by unfold tip; omega]
  · exact elsewhere d s p u

theorem shrink (lt : p < finish d) :
    Path machine ⟨3,tip d u,state d s p (u+1) true⟩ 1
      ⟨3,tip d u-1,state d s p u true⟩ := by
  have ne : partialTag d p (tip d u) ≠ .last := by
    rw [Ne,terminal]
    unfold tip; omega
  apply FieldLift.write (m := .left) rfl
  · simp +decide [show (3 : Fin 10).val = 3 from rfl,machine,state,tape,aux,save,unpack,ne,show tip d u ≠ p by unfold tip; omega,
      show ¬ tip d u ≤ (finish d : Int)+u by unfold tip; omega]
  · exact fun j e => (elsewhere d s p u j e).symm

theorem clear (lt : p < finish d) :
    Path machine ⟨3,(finish d : Int)+u,state d s p u true⟩ u
      ⟨3,finish d,state d s p 0 true⟩ := by
  induction u with
  | zero => simp; exact .refl _
  | succ u ih =>
    have g := shrink d s p u lt
    rw [show tip d u-1 = (finish d : Int)+u by unfold tip; omega,
      show tip d u = (finish d : Int)+(↑(u+1 : Nat) : Int) by unfold tip; omega] at g
    simpa only [Nat.add_comm 1 u] using join g ih

theorem wrap (lt : p < finish d) (h : u+1 = d.width) :
    Path machine ⟨2,tip d u,state d s p u true⟩ (1+u+1)
      ⟨5,(finish d : Int)-1,state d s p 0 true⟩ := by
  let v := state d s p u true
  have cmd : machine.transition 2 (v (tip d u)) = ⟨3,v (tip d u),.left⟩ := by
    simp +decide [machine,v,state,tape,aux,unpack,show StrideTape.limit d ≠ p by unfold StrideTape.limit; omega,
      show ¬ StrideTape.limit d ≤ (finish d : Int)+u by unfold StrideTape.limit; omega,
      show tip d u = StrideTape.limit d by unfold tip StrideTape.limit; omega]
  have g := InputCursor.unchanged rfl (show v (tip d u) = _ from rfl) cmd
  rw [show tip d u+Motion.left.offset = (finish d : Int)+u by
    unfold tip; simp [Motion.offset]; omega] at g
  have z : machine.transition 3 (state d s p 0 true (finish d)) =
      ⟨5,state d s p 0 true (finish d),.left⟩ := by
    simp +decide [show (3 : Fin 10).val = 3 from rfl,machine,state,tape,unpack,aux,(terminal d p _).mpr rfl]
  exact join (join g (clear d s p u lt)) (InputCursor.unchanged rfl rfl z)

end ATL.Complexity.StrideClock
