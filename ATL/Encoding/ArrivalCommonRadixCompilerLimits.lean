import ATL.Encoding.ArrivalCommonRadixCompilerComparison

/-! Compare like outputs, then separate the layout floor from the
stronger bound in the proof of LMO08 Theorem 4.2(3). -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open DirectCost

theorem outputTime (g : Bare.Game) :
    (encode (compact g)).length ≤ steps g := by
  have h := congrArg List.length (word g)
  rw [List.length_append,List.length_append] at h
  have e := Source.dictionary_eq g
  rw [steps,assemble,emit,RadixRow.steps,e]
  omega

theorem stress (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      C * g.states.val^2 * (Bare.attach g).game.transitionCount < 2*steps g := by
  obtain ⟨g,k,p,q,n,m,h⟩ := output_obstruction C cutoff
  exact ⟨g,k,p,q,n,m,Nat.lt_of_lt_of_le h (Nat.le_trans (outputTime g)
    (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem single (n : Nat) :
    2*steps (Pipeline.single n) ≤ 51200*(n+1)^2*indexWidth (1+(n+1)) := by
  let x := Bare.attach (Pipeline.single n)
  have e : x.game.transitionCount = n+1 := Measure.count n
  have u : B x ≤ 4*(n+1) := by
    change 1+1+1+x.game.transitionCount ≤ _
    omega
  have w : A x = indexWidth (1+(n+1)) := by
    rw [A,FiniteCGS.length_copies,e]
    change max 1 (indexWidth (1+(n+1))) = _
    exact Nat.max_eq_right (indexWidth_pos _)
  have h : 2*steps (Pipeline.single n) ≤ 3200*U x := refined _
  rw [layout,w,← Nat.mul_assoc] at h
  apply Nat.le_trans h
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_left u 2
  rw [Nat.mul_pow] at a
  omega

theorem separation (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      C * (2*steps g) < Pipeline.time g ∧
      (observed g []).tapes.core.out =
        (Pipeline.run (Pipeline.time g) (Pipeline.start (Bare.bits g))).extras.hits := by
  let l := 51200*C+cutoff
  let j := 2*l+2
  let m := (2:Nat)^j
  let n := m-1
  have pos : 0 < m := Nat.two_pow_pos _
  have em : n+1 = m := by unfold n; omega
  have big : cutoff < m := Nat.lt_of_le_of_lt (by unfold j l; omega) (Nat.lt_two_pow_self (n := j))
  refine ⟨Pipeline.single n,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · rw [Pipeline.inputSize]; omega
  · change cutoff < (Measure.one n).game.transitionCount
    rw [Measure.count,em]
    exact big
  · have w : indexWidth (1+m) ≤ j+1 := by
      apply (indexWidth_le_iff ..).mpr
      rw [Nat.pow_succ]
      change _ ∧ 1+m ≤ m*2
      omega
    have a : 51200*C < 2^l := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_two_pow_self)
    have b : j+1 ≤ 2^l*4 := by
      have := Nat.lt_two_pow_self (n := l)
      unfold j
      omega
    have r := Nat.mul_lt_mul_of_pos_right a (indexWidth_pos (1+m))
    have v := Nat.mul_le_mul_left (2^l) (Nat.le_trans w b)
    have eq : 2^l*(2^l*4) = m := by
      unfold m j
      rw [Nat.two_mul,Nat.pow_add 2 (l+l) 2,Nat.pow_add 2 l l,← Nat.mul_assoc]
    rw [eq] at v
    have z := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le r v) (Nat.pow_pos (n := 2) pos)
    have h := single n
    have t := Pipeline.lower n
    rw [em] at h t
    rw [← Nat.pow_succ] at z
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C h)
    rw [Nat.mul_assoc 51200,← Nat.mul_assoc C,
      Nat.mul_comm C 51200,Nat.mul_left_comm (51200*C)]
    exact Nat.lt_of_lt_of_le z (Nat.le_trans (Nat.le_mul_of_pos_left (m^3) (by decide : 0 < 2)) t)
  · rw [observed,(physical _ _).1,(Pipeline.physical _).1]
    rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
