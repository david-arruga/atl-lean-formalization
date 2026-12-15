import ATL.Complexity.StreamLoop

/-! From the unmodified word and adjacent report, given a directory
of field starts, construct all required hits in table order. -/
namespace ATL.Complexity.GameStream
open Encoding FieldCell FieldDirectory DecisionLink RegionPass HitPrefix

variable (clock : Bool) (x : GameInput) (s : Fin x.states.val) (r : Report x.states.val)

def row : FieldDirectory.Row :=
  ⟨WordAddress.start x s,indexWidth x.states.val,entries (x.rows s).menus,
    indexWidth_pos _,entries_pos _,clock⟩

theorem size : (GameQuery.hits x s r).length = (row clock x s).count :=
  GameQuery.length x s r

theorem endBound : finish (row clock x s) ≤ (encodeGame x).length := by
  obtain ⟨a,b,e,l⟩ := WordAddress.split x s
  rw [e,List.length_append,List.length_append,tableBlock_length,l]
  unfold finish addr row
  dsimp only
  omega

theorem step (n : Nat) (lt : n < (row clock x s).count) :
    let d := row clock x s
    let w := encodeGame x
    let bs := GameQuery.hits x s r
    let v := HitField.source w r
    ∃ t ≤ 10*(w.length+2)^2+(2*w.length+2), Call StreamLoop.body (addr d n)
      (StreamLoop.stage d v bs n) t (decide (n+1 < d.count))
      (addr d (n+1)) (StreamLoop.stage d v bs (n+1)) := by
  let d := row clock x s
  let w := encodeGame x
  let bs := GameQuery.hits x s r
  let v := HitField.source w r
  let u := bs.take n
  let p : Int := addr d (n+1)
  have h : n < bs.length := by rw [size clock]; exact lt
  have l : u.length = n := by simp [u,Nat.le_of_lt h]
  have g : FieldPlan.Window x.states.val (HitSchedule.offset x s n) (layer d u) :=
    window d u rfl lt
  obtain ⟨t,a,y⟩ := SuccessorStep.encoded (layer d u) x s r n h g
  have bound : finish d ≤ w.length := endBound clock x s
  have rng := range d lt
  have top : slot d u < p := by unfold slot p; omega
  have q := AppendHit.call d v p u bs[n] top (by unfold p; omega) (FieldBoundary.raw ..) (by
    intro i _ _
    have eq := FieldBoundary.raw w r i
    change HitField.source w r i ≠ _
    intro bad
    rw [bad] at eq
    contradiction)
  have e : (tag d p == .more) = decide (n+1 < d.count) := by
    unfold p
    rw [FieldDirectory.next d lt]
    by_cases b : n+1 < d.count <;> simp [b]
  rw [e] at q
  dsimp only
  unfold StreamLoop.stage
  rw [List.take_succ_eq_append_getElem h]
  exact ⟨_,Nat.add_le_add a (by unfold p; unfold w at bound; omega),PaintLink.call _ y q⟩

theorem call :
    let d := row clock x s
    let w := encodeGame x
    let v := HitField.source w r
    ∃ t ≤ 14*(w.length+2)^3, Call StreamLoop.machine d.start (tape (layer d []) v) t true
      d.start (tape (layer d (GameQuery.hits x s r)) v) := by
  let N := (encodeGame x).length
  let d := row clock x s
  obtain ⟨t,l,p⟩ := StreamLoop.run d (HitField.source (encodeGame x) r) (GameQuery.hits x s r)
    (B := 10*(N+2)^2+(2*N+2)) (step clock x s r) (size clock x s r)
  have cap : finish d ≤ N := endBound clock x s
  have len := room d d.count
  change d.start+d.count ≤ finish d at len
  have b : N+2 ≤ (N+2)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have c := Nat.mul_le_mul (show d.count ≤ N+2 by omega)
    (show 10*(N+2)^2+(2*N+2)+2 ≤ 12*(N+2)^2 by omega)
  rw [Nat.mul_left_comm,Nat.mul_comm (N+2),← Nat.pow_succ] at c
  have e : (N+2)^2 ≤ (N+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨t,?_,p⟩
  change _ ≤ 12*(N+2)^3 at c
  change t ≤ 14*(N+2)^3
  omega

end ATL.Complexity.GameStream
