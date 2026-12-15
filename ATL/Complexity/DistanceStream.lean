import ATL.Complexity.DistanceLoop

/-! No caller-supplied width or field directory. The source pins
are the two boundaries of the initial-state index. -/
namespace ATL.Complexity.DistanceStream
open Encoding FieldDirectory FieldCell DecisionLink DecisionSeq DistanceTape RegionPass

abbrev prepare := follow DistanceLoop.machine DistanceLoop.seek
abbrev machine := follow prepare CompactStream.machine

variable (x : GameInput) (s : Fin x.states.val) (r : Report x.states.val)
def tags (i : Int) : Tag :=
  if i = WordAddress.start x s then .first else
    if i = finish (GameStream.row true x s) then .last else .plain

def input := view (tags x s) (HitField.source (encodeGame x) r)
  (pair (ReadoutPrefix.pos x) (ReadoutPrefix.limit x)) (some (finish (GameStream.row true x s)))

theorem room : ReadoutPrefix.limit x ≤ WordAddress.start x s := by
  unfold ReadoutPrefix.limit ReadoutPrefix.pos GameHeaders.consumed WordAddress.start
  omega

theorem tagStart (i : Int) : tags x s i = .first ↔ i = WordAddress.start x s := by
  unfold tags
  split <;> (try split) <;> simp_all

theorem bridge (d : FieldDirectory.Row) (v : Tape 21) :
    view (fun j => if j = d.start then .first else if j = finish d then .last else .plain)
      v DistanceMove.empty (some (StrideTape.limit d)) = tape (CompactStream.layout d []) v := by
  funext j
  by_cases h : j = StrideTape.limit d
  · subst j; simp [view,tape,CompactStream.layout,DistanceMove.empty]
  · simp [view,tape,CompactStream.layout,DistanceMove.empty,h,Ne.symm h]

theorem setup :
    let N := (encodeGame x).length
    ∃ t ≤ 5*(N+2)^2, Call prepare (ReadoutPrefix.limit x) (input x s r) t true
      (WordAddress.start x s) (CompactStream.image x s r []) := by
  let d := GameStream.row true x s
  let N := (encodeGame x).length
  let a := ReadoutPrefix.pos x
  let b := ReadoutPrefix.limit x
  let v := HitField.source (encodeGame x) r
  let D := indexWidth x.states.val
  have pos : 0 < D := indexWidth_pos _
  have g : b = a+D := rfl
  have z : b ≤ d.start := room x s
  have l : d.start ≤ finish d := Nat.le_trans (Nat.le_add_right ..) (FieldDirectory.room d d.count)
  have cap : finish d ≤ N := GameStream.endBound true x s
  obtain ⟨t,h,p⟩ := DistanceLoop.run (tags x s) v a (2*N) (D-1) b (finish d)
    (by omega) (by omega) (by omega) (by omega)
  rw [show (finish d : Int)+(↑(D-1 : Nat) : Int)+1 = StrideTape.limit d by
    unfold StrideTape.limit; change _ = (finish d : Int)+D; omega] at p
  have y := DistanceLoop.reach (tags x s) v a d.start (StrideTape.limit d) (by omega) (tagStart x s)
  have e : view (tags x s) v DistanceMove.empty (some (StrideTape.limit d)) =
      CompactStream.image x s r [] := by
    exact bridge d v
  have u := pass p y
  rw [e] at u
  have m := Nat.mul_le_mul (show D-1+1 ≤ N+2 by omega) (show 2*(2*N)+8 ≤ 4*(N+2) by omega)
  rw [Nat.mul_left_comm (N+2),← Nat.pow_two] at m
  have k : N+2 ≤ (N+2)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨_,?_,u⟩
  change _ ≤ 5*(N+2)^2
  omega

theorem call :
    ∃ t ≤ 20*((encodeGame x).length+2)^3,
      Call machine (ReadoutPrefix.limit x) (input x s r) t true (WordAddress.start x s)
        (CompactStream.image x s r (GameQuery.hits x s r)) := by
  obtain ⟨t,l,p⟩ := setup x s r
  obtain ⟨u,h,g⟩ := CompactStream.call x s r
  let n := (encodeGame x).length+2
  have a : 2*n^2 ≤ n^3 := by
    rw [show 3 = 2+1 by decide,Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by unfold n; omega)
  unfold n at a
  exact ⟨_,by omega,pass p g⟩

end ATL.Complexity.DistanceStream
