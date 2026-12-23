import ATL.Encoding.RelationStackSeed

/-! Control tables for unpacking. Include even the nested row
translator, which the validated stream reader need not call. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def gaugeCode : Numbering Gauge.PC 10 where
  encode
    | .skip => 0
    | .loop => 1
    | .reverse => 2
    | .carry => 3
    | .back => 4
    | .restore => 5
    | .first => 6
    | .emit => 7
    | .done => 8
    | .fault => 9
  decode i := match i.val with
    | 0 => .skip
    | 1 => .loop
    | 2 => .reverse
    | 3 => .carry
    | 4 => .back
    | 5 => .restore
    | 6 => .first
    | 7 => .emit
    | 8 => .done
    | _ => .fault
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def ticketCode : Numbering Ticket.PC 8 where
  encode
    | .header => 0
    | .payload => 1
    | .write => 2
    | .carry => 3
    | .restore => 4
    | .turn => 5
    | .done => 6
    | .fault => 7
  decode i := match i.val with
    | 0 => .header
    | 1 => .payload
    | 2 => .write
    | 3 => .carry
    | 4 => .restore
    | 5 => .turn
    | 6 => .done
    | _ => .fault
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def modeCode : Numbering Stack.Mode 13 where
  encode
    | .load => 0
    | .ask => 1
    | .header => 2
    | .body => 3
    | .tag => 4
    | .reset => 5
    | .rewind => 6
    | .finish => 7
    | .turn => 8
    | .count => 9
    | .send => 10
    | .done => 11
    | .fault => 12
  decode i := match i.val with
    | 0 => .load
    | 1 => .ask
    | 2 => .header
    | 3 => .body
    | 4 => .tag
    | 5 => .reset
    | 6 => .rewind
    | 7 => .finish
    | 8 => .turn
    | 9 => .count
    | 10 => .send
    | 11 => .done
    | _ => .fault
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def flagCode : Numbering (Option Bool) 3 :=
  (Numbering.unit.sum bitCode).transport
    (fun | none => .inl () | some b => .inr b)
    (fun | .inl _ => none | .inr b => some b)
    (by intro p; cases p <;> rfl) (by intro v; rcases v with ⟨⟩|b <;> rfl)

def cpuCode : Numbering Stack.CPU 39 :=
  (modeCode.prod flagCode).transport (fun p => (p.mode,p.flag))
    (fun z => ⟨z.1,z.2⟩) (fun _ => rfl) (fun _ => rfl)

def pilotCode : Numbering Pilot.PC 17 :=
  (gaugeCode.sum (Numbering.fin 7)).transport
    (fun p => match p with
      | .width p => (.inl p)
      | .players => (.inr 0)
      | .atoms => (.inr 1)
      | .states => (.inr 2)
      | .point => (.inr 3)
      | .restore => (.inr 4)
      | .done => (.inr 5)
      | .fault => (.inr 6))
    (fun p => match p with
      | (.inl p) => .width p
      | (.inr 0) => .players
      | (.inr 1) => .atoms
      | (.inr 2) => .states
      | (.inr 3) => .point
      | (.inr 4) => .restore
      | (.inr 5) => .done
      | (.inr _) => .fault)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|i <;> try rfl
      revert i
      decide)

def translatorCode : Numbering RowMachine.PC 67 :=
  (layerCode.sum (ticketCode.sum (cpuCode.sum (Numbering.fin 6)))).transport
    (fun p => match p with
      | .generate p => (.inl p)
      | .tag p => (.inr (.inl p))
      | .emit p => (.inr (.inr (.inl p)))
      | .labels => (.inr (.inr (.inr 0)))
      | .reverse => (.inr (.inr (.inr 1)))
      | .duplicate => (.inr (.inr (.inr 2)))
      | .erase => (.inr (.inr (.inr 3)))
      | .clear => (.inr (.inr (.inr 4)))
      | .done => (.inr (.inr (.inr 5))))
    (fun p => match p with
      | (.inl p) => .generate p
      | (.inr (.inl p)) => .tag p
      | (.inr (.inr (.inl p))) => .emit p
      | (.inr (.inr (.inr 0))) => .labels
      | (.inr (.inr (.inr 1))) => .reverse
      | (.inr (.inr (.inr 2))) => .duplicate
      | (.inr (.inr (.inr 3))) => .erase
      | (.inr (.inr (.inr 4))) => .clear
      | (.inr (.inr (.inr _))) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|p|p|i <;> try rfl
      revert i
      decide)

def feedCode : Numbering Feed.PC 82 :=
  (translatorCode.sum (Numbering.fin 15)).transport
    (fun p => match p with
      | .invoke p => (.inl p)
      | .next => (.inr 0)
      | .labels => (.inr 1)
      | .mask => (.inr 2)
      | .width => (.inr 3)
      | .restore => (.inr 4)
      | .player => (.inr 5)
      | .digit => (.inr 6)
      | .copy => (.inr 7)
      | .back => (.inr 8)
      | .erase => (.inr 9)
      | .move => (.inr 10)
      | .reset => (.inr 11)
      | .dest => (.inr 12)
      | .done => (.inr 13)
      | .fault => (.inr 14))
    (fun p => match p with
      | (.inl p) => .invoke p
      | (.inr 0) => .next
      | (.inr 1) => .labels
      | (.inr 2) => .mask
      | (.inr 3) => .width
      | (.inr 4) => .restore
      | (.inr 5) => .player
      | (.inr 6) => .digit
      | (.inr 7) => .copy
      | (.inr 8) => .back
      | (.inr 9) => .erase
      | (.inr 10) => .move
      | (.inr 11) => .reset
      | (.inr 12) => .dest
      | (.inr 13) => .done
      | (.inr _) => .fault)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|i <;> try rfl
      revert i
      decide)

def streamsCode : Numbering Streams.PC 102 :=
  (pilotCode.sum (feedCode.sum (Numbering.fin 3))).transport
    (fun p => match p with
      | .boot p => (.inl p)
      | .scan p => (.inr (.inl p))
      | .clear => (.inr (.inr 0))
      | .next => (.inr (.inr 1))
      | .done => (.inr (.inr 2)))
    (fun p => match p with
      | (.inl p) => .boot p
      | (.inr (.inl p)) => .scan p
      | (.inr (.inr 0)) => .clear
      | (.inr (.inr 1)) => .next
      | (.inr (.inr _)) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|p|i <;> try rfl
      revert i
      decide)

def unpackCode : Numbering Unpack.PC 108 :=
  (streamsCode.sum (Numbering.fin 6)).transport
    (fun p => match p with
      | .scan p => (.inl p)
      | .input => (.inr 0)
      | .labels => (.inr 1)
      | .menus => (.inr 2)
      | .dest => (.inr 3)
      | .point => (.inr 4)
      | .done => (.inr 5))
    (fun p => match p with
      | (.inl p) => .scan p
      | (.inr 0) => .input
      | (.inr 1) => .labels
      | (.inr 2) => .menus
      | (.inr 3) => .dest
      | (.inr 4) => .point
      | (.inr _) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|i <;> try rfl
      revert i
      decide)

end ATL.Encoding.Listed.Relation.StackSweep
