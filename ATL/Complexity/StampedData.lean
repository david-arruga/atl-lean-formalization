import ATL.Complexity.StampLoop

/-! Initialize and mark all rows from cell zero on canonical words. -/
namespace ATL.Complexity.StampedData
open Encoding Block DecisionSeq DecisionLink RowTrack LabelAddress RowOffsets ProgramIndex

abbrev start := StampRow.extend (AlphabetLift.extend 6 GamePrefix.machine)
abbrev count := StampRow.extend (BankCopy.machine 2)
abbrev machine := follow start (follow count StampRow.machine)

variable (x : GameInput)
def tailBits := (records x).flatten ++ payload x

theorem split : encodeGame x = header x ++ tailBits x := by
  rw [ProgramIndex.split,data_eq,List.append_assoc]; rfl

theorem lead :
    FieldGap.headers x.players x.atoms x.states ++ putIndex x.start [] = header x := by
  simp [header,FieldGap.headers,GameHeaders.bits,index]

theorem prefixCall :
    let w := encodeGame x
    ∃ t ≤ 16*(w.length+2)^2, Call start 0 (Machine.initialTape w) t true (header x).length
      (Machine.initialTape w) := by
  obtain ⟨t,l,p⟩ := GamePrefix.success x.players x.atoms x.states x.start (tailBits x)
  have e : GamePrefix.word x.players x.atoms x.states x.start (tailBits x) = encodeGame x := by
    rw [split]; simp [header,GamePrefix.word,GameHeaders.bits,index,← putIndex_append]
  have h : GamePrefix.cut x.players x.atoms x.states = (header x).length := by
    rw [← lead,List.length_append,FieldGap.size,putIndex_length,GamePrefix.cut]; simp
  rw [e,h] at p
  rw [e] at l
  have y := StampRow.call clear (AlphabetLift.call 6 p)
  simp only [StampRow.image,AlphabetLift.initial,RowTrack.initial] at y
  exact ⟨_,Nat.le_trans l (RowHandoff.quadratic _),y⟩

theorem body :
    let w := encodeGame x
    ∃ t ≤ 50*(w.length+5)^6+w.length, Call (follow count StampRow.machine)
      (header x).length (Machine.initialTape w) t true (data x).length
      (tape (marks x) (Machine.initialTape w)) := by
  let rs := (List.finRange x.states.val).map x.rows
  have len : rs.length = x.states.val := by simp [rs]
  have bits : rs.map GameRow.bits = records x := by simp [rs,records,Function.comp_def]
  have room := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have pos := x.states.property
  have loop := StampLoop.run x.players x.atoms x.states rs (putIndex x.start []) (payload x)
    clear (by intro h; rw [h,List.length_nil] at len; omega) (by
      rw [bits,lead,len]; rw [split] at room; exact room)
  dsimp only at loop
  rw [lead,bits,len,← show encodeGame x = header x ++ ((records x).flatten ++ payload x)
    from split x] at loop
  obtain ⟨u,l,h⟩ := loop
  obtain ⟨t,le,p⟩ := BankStart.states x.players x.atoms x.states (putIndex x.start []) (tailBits x)
  rw [lead,← split] at le p
  have c := StampRow.call clear p
  simp only [StampRow.image,AlphabetLift.initial,RowTrack.initial] at c h
  have a := pass c h
  have bound := Nat.mul_le_mul_right (StampRow.cost (encodeGame x).length) room
  have high := RowBlock.bound (encodeGame x).length
  unfold StampRow.cost at l bound
  simp only [Nat.mul_add,Nat.mul_one] at bound l
  rw [data_eq,List.length_append (as := header x)]
  exact ⟨_,by omega,a⟩

end ATL.Complexity.StampedData
