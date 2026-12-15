import ATL.Complexity.DistanceErase

/-! Complete local stream generation. Given the adjacent report,
two header pins and table endpoints, the machine consumes the pins,
keeps both endpoints and leaves precisely the packed truth stream. -/
namespace ATL.Complexity.SuccessorStream
open Encoding FieldDirectory FieldCell DecisionLink DecisionSeq RegionPass GameStream

abbrev machine := follow DistanceStream.machine DistanceErase.machine

variable (x : GameInput) (s : Fin x.states.val) (r : Report x.states.val)

def output :=
  tape (DistanceErase.clean (row true x s) (GameQuery.hits x s r))
    (HitField.source (encodeGame x) r)

theorem call :
    ∃ t ≤ 21*((encodeGame x).length+2)^3,
      Call machine (ReadoutPrefix.limit x) (DistanceStream.input x s r) t true
        (WordAddress.start x s) (output x s r) := by
  let d := row true x s
  let v := HitField.source (encodeGame x) r
  let N := (encodeGame x).length
  obtain ⟨t,l,p⟩ := DistanceStream.call x s r
  have g := DistanceErase.call d v (GameQuery.hits x s r) (GameStream.size true x s r)
  have f : finish d ≤ N := endBound true x s
  have z : d.width ≤ N := by
    have := Nat.mul_le_mul_right d.width d.nonempty
    rw [Nat.one_mul] at this
    unfold finish addr at f; omega
  have h : 4*(N+2) ≤ (N+2)^3 := by
    have e : 4 ≤ (N+2)^2 := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
    rw [show 3 = 2+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ e
  refine ⟨_,?_,pass p g⟩
  change t+ (2*(StrideTape.limit d-d.start).toNat+1) ≤ 21*(N+2)^3
  change t ≤ 20*(N+2)^3 at l
  unfold StrideTape.limit
  omega

theorem data (j : Int) :
    (read (output x s r j)).2 = HitField.source (encodeGame x) r j := by
  rw [output,tape,unpack]

theorem bit (n : Nat) (lt : n < (GameQuery.hits x s r).length) :
    (read (output x s r (WordAddress.start x s+n : Nat))).1.out =
      some (GameQuery.hits x s r)[n] := by
  let d := row true x s
  rw [output,tape,unpack]
  change (DistanceErase.clean d (GameQuery.hits x s r) (d.start+n : Nat)).out = _
  simp only [DistanceErase.clean,if_neg (by omega : ¬ (↑(d.start+n : Nat) : Int) < d.start),
    show ((↑(d.start+n : Nat) : Int)-d.start).toNat = n by omega,List.getElem?_eq_getElem lt]

theorem outside (j : Int) (h : j < WordAddress.start x s ∨
    (WordAddress.start x s : Int)+(GameQuery.hits x s r).length ≤ j) :
    (read (output x s r j)).1.out = none := by
  rw [output,tape,unpack]
  change (if j < WordAddress.start x s then none else
    (GameQuery.hits x s r)[(j-WordAddress.start x s).toNat]?) = none
  split
  · rfl
  · exact List.getElem?_eq_none (by omega)

end ATL.Complexity.SuccessorStream
