import ATL.Encoding.RelationStackBatch

/-! Explicit state codes for the row loop. The index ranges depend
only on the four control tables, never on a game or mask. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def cutCode : Numbering Cut.PC 4 where
  encode
    | .pick => 0
    | .field => 1
    | .restore => 2
    | .done => 3
  decode i := match i.val with
    | 0 => .pick
    | 1 => .field
    | 2 => .restore
    | _ => .done
  decode_encode p := by
    cases p <;> rfl
  encode_decode i := by revert i; decide

def layerCode : Numbering Layer.PC 14 where
  encode
    | .flip => 0
    | .next => 1
    | .choose => 2
    | .record => 3
    | .grow => 4
    | .length => 5
    | .code => 6
    | .payload => 7
    | .rewind => 8
    | .clear => 9
    | .erase => 10
    | .swap => 11
    | .done => 12
    | .fault => 13
  decode i := match i.val with
    | 0 => .flip
    | 1 => .next
    | 2 => .choose
    | 3 => .record
    | 4 => .grow
    | 5 => .length
    | 6 => .code
    | 7 => .payload
    | 8 => .rewind
    | 9 => .clear
    | 10 => .erase
    | 11 => .swap
    | 12 => .done
    | _ => .fault
  decode_encode p := by
    cases p <;> rfl
  encode_decode i := by revert i; decide

def gatherCode : Numbering Gather.PC 38 where
  encode
    | .outer => 0
    | .header => 1
    | .key false => 2
    | .key true => 3
    | .action false false => 4
    | .action false true => 5
    | .action true false => 6
    | .action true true => 7
    | .mask false => 8
    | .mask true => 9
    | .candidate false => 10
    | .candidate true => 11
    | .inner => 12
    | .skip => 13
    | .pick false => 14
    | .pick true => 15
    | .compare false false => 16
    | .compare false true => 17
    | .compare true false => 18
    | .compare true true => 19
    | .moreX false => 20
    | .moreX true => 21
    | .moreY false => 22
    | .moreY true => 23
    | .restore false => 24
    | .restore true => 25
    | .reset false => 26
    | .reset true => 27
    | .emit false => 28
    | .emit true => 29
    | .profiles => 30
    | .destinations => 31
    | .release => 32
    | .drain => 33
    | .count => 34
    | .discard => 35
    | .advance => 36
    | .done => 37
  decode i := match i.val with
    | 0 => .outer
    | 1 => .header
    | 2 => .key false
    | 3 => .key true
    | 4 => .action false false
    | 5 => .action false true
    | 6 => .action true false
    | 7 => .action true true
    | 8 => .mask false
    | 9 => .mask true
    | 10 => .candidate false
    | 11 => .candidate true
    | 12 => .inner
    | 13 => .skip
    | 14 => .pick false
    | 15 => .pick true
    | 16 => .compare false false
    | 17 => .compare false true
    | 18 => .compare true false
    | 19 => .compare true true
    | 20 => .moreX false
    | 21 => .moreX true
    | 22 => .moreY false
    | 23 => .moreY true
    | 24 => .restore false
    | 25 => .restore true
    | 26 => .reset false
    | 27 => .reset true
    | 28 => .emit false
    | 29 => .emit true
    | 30 => .profiles
    | 31 => .destinations
    | 32 => .release
    | 33 => .drain
    | 34 => .count
    | 35 => .discard
    | 36 => .advance
    | _ => .done
  decode_encode p := by
    cases p <;> first | rfl | (rename_i b; cases b <;> first | rfl | (rename_i a; cases a <;> rfl))
  encode_decode i := by revert i; decide

abbrev stageType {Q R I : Type} (_ : Stage Q R I) := Q

def batchCode : FiniteCode (stageType (batchStage ())) :=
  ⟨_,Numbering.unit.sum ((cutCode.sum Numbering.unit).sum
    ((layerCode.sum Numbering.unit).sum
      ((copyCode.sum Numbering.unit).sum (gatherCode.sum Numbering.unit))))⟩

end ATL.Encoding.Listed.Relation.StackSweep
