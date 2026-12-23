import ATL.Encoding.RelationStackParse

/-! The three log ports are distinct from the fifteen physical lanes.
The control also remembers a one-bit patch for the second sweep. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

def logPortCode : Numbering Reader.Port 3 where
  encode
    | .left => 0
    | .mask => 1
    | .right => 2
  decode i := match i.val with
    | 0 => .left
    | 1 => .mask
    | _ => .right
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def readerModeCode : Numbering Reader.Serial.Mode 70 :=
  (((Numbering.fin 15).prod logPortCode).sum ((logPortCode.prod bitCode).sum
    ((logPortCode.prod twoFlags).sum (Numbering.fin 7)))).transport
    (fun p => match p with
      | .states a => (.inl (0,a))
      | .build a => (.inl (1,a))
      | .carry a => (.inl (2,a))
      | .unwind a => (.inl (3,a))
      | .turn a => (.inl (4,a))
      | .rows a => (.inl (5,a))
      | .labels a => (.inl (6,a))
      | .restore a => (.inl (7,a))
      | .menus a => (.inl (8,a))
      | .menu a => (.inl (9,a))
      | .proposals a => (.inl (10,a))
      | .proposal a => (.inl (11,a))
      | .members a => (.inl (12,a))
      | .reset a => (.inl (13,a))
      | .clear a => (.inl (14,a))
      | .index a b => (.inr (.inl (a,b)))
      | .compare a b c => (.inr (.inr (.inl (a,b,c))))
      | .players => (.inr (.inr (.inr 0)))
      | .atoms => (.inr (.inr (.inr 1)))
      | .mask => (.inr (.inr (.inr 2)))
      | .rewind => (.inr (.inr (.inr 3)))
      | .eof => (.inr (.inr (.inr 4)))
      | .done => (.inr (.inr (.inr 5)))
      | .bad => (.inr (.inr (.inr 6))))
    (fun p => match p with
      | (.inl (0,a)) => .states a
      | (.inl (1,a)) => .build a
      | (.inl (2,a)) => .carry a
      | (.inl (3,a)) => .unwind a
      | (.inl (4,a)) => .turn a
      | (.inl (5,a)) => .rows a
      | (.inl (6,a)) => .labels a
      | (.inl (7,a)) => .restore a
      | (.inl (8,a)) => .menus a
      | (.inl (9,a)) => .menu a
      | (.inl (10,a)) => .proposals a
      | (.inl (11,a)) => .proposal a
      | (.inl (12,a)) => .members a
      | (.inl (13,a)) => .reset a
      | (.inl (_,a)) => .clear a
      | (.inr (.inl (a,b))) => .index a b
      | (.inr (.inr (.inl (a,b,c)))) => .compare a b c
      | (.inr (.inr (.inr 0))) => .players
      | (.inr (.inr (.inr 1))) => .atoms
      | (.inr (.inr (.inr 2))) => .mask
      | (.inr (.inr (.inr 3))) => .rewind
      | (.inr (.inr (.inr 4))) => .eof
      | (.inr (.inr (.inr 5))) => .done
      | (.inr (.inr (.inr _))) => .bad)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with ⟨i,a⟩|⟨a,b⟩|⟨a,b,c⟩|i
      · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
          revert i; decide
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      · rfl
      · rfl
      · revert i
        decide)

def readerCode : Numbering ReaderPC 210 := readerModeCode.sum (readerModeCode.prod bitCode)

end ATL.Encoding.Listed.Relation.StackSweep
