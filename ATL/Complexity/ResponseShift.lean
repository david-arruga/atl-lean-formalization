import ATL.Complexity.StreamTransfer

/-! Shift the generated successor answers one cell to the right.
The first table cell becomes a visible stop and the cell after the
shifted stream remains blank.  Only the auxiliary answer component
changes: tags, saved fields and the entire data track are preserved. -/
namespace ATL.Complexity.ResponseShift
open Encoding FieldCell FieldDirectory DecisionLink TickPath

abbrev P := Fin 6

def carry : Bool → P
  | false => 1
  | true => 2

def done : Bool → P
  | false => 4
  | true => 5

def writeOut (x : Big) (o : Option Bool) : Big :=
  pack { (read x).1 with out := o } (read x).2

@[simp] theorem read_writeOut (x : Big) (o : Option Bool) :
    read (writeOut x o) = ({ (read x).1 with out := o }, (read x).2) := by
  rw [writeOut,unpack]

def machine (answer : Bool) : Machine 6 864 where
  start := 0
  answer p := if p == 4 then some false else if p == 5 then some true else none
  transition p x :=
    let a := (read x).1
    if p == 0 then match a.out with
      | none => ⟨4, x, .stay⟩
      | some b => ⟨carry b, writeOut x none, .right⟩
    else if p == 1 then
      match a.out with
      | none => ⟨3, writeOut x (some false), .right⟩
      | some c => ⟨carry c, writeOut x (some false), .right⟩
    else if p == 2 then
      match a.out with
      | none => ⟨3, writeOut x (some true), .right⟩
      | some c => ⟨carry c, writeOut x (some true), .right⟩
    else if p == 3 then
      if a.tag == .first then ⟨done answer, x, .stay⟩ else ⟨3, x, .left⟩
    else ⟨p, x, .stay⟩

def tag (d : FieldDirectory.Row) (j : Int) :=
  if j = d.start then Tag.first else if j = finish d then Tag.last else Tag.plain

/-- Tape after `n` source positions have been consumed.  At positive `n`
the last consumed value is held in finite control, so only the earlier
values have already moved. -/
def stage (d : FieldDirectory.Row) (xs : Word) (n : Nat) : Layer := fun j =>
  ⟨tag d j,
    if j = d.start then none else if j < d.start then none else
      if j < d.start+n then xs[(j-d.start-1).toNat]?
      else xs[(j-d.start).toNat]?,
    none⟩

def output (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) :=
  tape (stage d xs (xs.length+1)) s

theorem stage_one (d : FieldDirectory.Row) (b : Bool) (bs : Word) (j : Int)
    (ne : j ≠ d.start) :
    stage d (b :: bs) 1 j = DistanceErase.clean d (b :: bs) j := by
  by_cases lo : j < d.start
  · simp [stage,DistanceErase.clean,tag,ne,lo]
  · have far : ¬ j < (d.start : Int)+1 := by omega
    simp [stage,DistanceErase.clean,tag,ne,lo,far]

theorem stage_next (d : FieldDirectory.Row) (xs : Word) (n : Nat) (j : Int)
    (ne : j ≠ (d.start : Int)+n) :
    stage d xs (n+1) j = stage d xs n j := by
  by_cases at0 : j = d.start
  · simp [stage,at0]
  by_cases lo : j < d.start
  · simp [stage,at0,lo]
  by_cases before : j < (d.start : Int)+n
  · have before' : j < (d.start : Int)+(n+1) := by omega
    simp [stage,at0,lo,before,before']
  · have after : ¬ j < (d.start : Int)+(n+1) := by omega
    simp [stage,at0,lo,before,after]

theorem start_step (d : FieldDirectory.Row) (s : Tape 21) (b : Bool) (bs : Word) (answer : Bool) :
    Path (machine answer) ⟨0,d.start,tape (DistanceErase.clean d (b :: bs)) s⟩ 1
      ⟨carry b,d.start+1,tape (stage d (b :: bs) 1) s⟩ := by
  have h : Path (machine answer)
      ⟨0,d.start,tape (DistanceErase.clean d (b :: bs)) s⟩ 1
      ⟨carry b,d.start+Motion.right.offset,tape (stage d (b :: bs) 1) s⟩ := by
    apply FieldLift.write rfl
    · simp [machine,DistanceErase.clean,stage,tag,tape,writeOut,unpack]
    · intro j ne
      simp only [tape]
      rw [stage_one d b bs j ne]
  simpa [Motion.offset] using h

theorem carry_step (d : FieldDirectory.Row) (s : Tape 21) (xs : Word) (answer : Bool)
    (n : Nat) (pos : 0 < n) (lt : n < xs.length) :
    Path (machine answer)
      ⟨carry xs[n-1],d.start+n,tape (stage d xs n) s⟩ 1
      ⟨carry xs[n],d.start+n+1,tape (stage d xs (n+1)) s⟩ := by
  have h : Path (machine answer)
      ⟨carry xs[n-1],d.start+n,tape (stage d xs n) s⟩ 1
      ⟨carry xs[n],d.start+n+Motion.right.offset,tape (stage d xs (n+1)) s⟩ := by
    apply FieldLift.write (by cases xs[n-1] <;> simp [machine,carry])
    · have ne0 : (d.start : Int)+(n : Int) ≠ d.start := by omega
      have lo0 : ¬ (d.start : Int)+(n : Int) < d.start := by omega
      have next : (d.start : Int)+(n : Int) < (d.start : Int)+(n+1) := by omega
      simp [machine,carry,stage,tape,unpack,writeOut,List.getElem?_eq_getElem lt,
        List.getElem?_eq_getElem (show n-1 < xs.length by omega),
        ne0,lo0,next,
        show ((d.start : Int)+(n : Int)-d.start).toNat = n by omega,
        show ((d.start : Int)+(n : Int)-d.start-1).toNat = n-1 by omega]
      cases xs[n-1] <;> cases xs[n] <;> rfl
    · intro j ne
      simp only [tape]
      rw [stage_next d xs n j ne]
  simpa [Motion.offset] using h

theorem carry_last (d : FieldDirectory.Row) (s : Tape 21) (xs : Word) (answer : Bool)
    (n : Nat) (pos : 0 < n) (len : n = xs.length) :
    Path (machine answer)
      ⟨carry xs[n-1],d.start+n,tape (stage d xs n) s⟩ 1
      ⟨3,d.start+n+1,tape (stage d xs (n+1)) s⟩ := by
  subst n
  have h : Path (machine answer)
      ⟨carry xs[xs.length-1],d.start+xs.length,tape (stage d xs xs.length) s⟩ 1
      ⟨3,d.start+xs.length+Motion.right.offset,tape (stage d xs (xs.length+1)) s⟩ := by
    apply FieldLift.write (by cases xs[xs.length-1] <;> simp [machine,carry])
    · have ne0 : (d.start : Int)+(xs.length : Int) ≠ d.start := by omega
      have lo0 : ¬ (d.start : Int)+(xs.length : Int) < d.start := by omega
      have next : (d.start : Int)+(xs.length : Int) <
          (d.start : Int)+(xs.length+1) := by omega
      simp [machine,carry,stage,tape,unpack,writeOut,
        List.getElem?_eq_getElem (show xs.length-1 < xs.length by omega),
        ne0,lo0,next,
        show ((d.start : Int)+(xs.length : Int)-d.start).toNat = xs.length by omega,
        show ((d.start : Int)+(xs.length : Int)-d.start-1).toNat = xs.length-1 by omega]
      cases xs[xs.length-1] <;> rfl
    · intro j ne
      simp only [tape]
      rw [stage_next d xs xs.length j ne]
  simpa [Motion.offset] using h

theorem carry_path (d : FieldDirectory.Row) (s : Tape 21) (xs : Word) (answer : Bool)
    (n : Nat) (pos : 0 < n) (le : n ≤ xs.length) :
    Path (machine answer)
      ⟨carry xs[n-1],d.start+n,tape (stage d xs n) s⟩ (xs.length-n+1)
      ⟨3,d.start+xs.length+1,tape (stage d xs (xs.length+1)) s⟩ := by
  induction h : xs.length-n generalizing n with
  | zero =>
      have len : n = xs.length := by omega
      simpa [len] using carry_last d s xs answer n pos len
  | succ k ih =>
      have lt : n < xs.length := by omega
      have one := carry_step d s xs answer n pos lt
      have tail := ih (n+1) (by omega) (by omega) (by omega)
      have both := join one tail
      simpa [show n+1-1 = n by omega,Int.natCast_add,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using both

theorem shifted (d : FieldDirectory.Row) (s : Tape 21) (b : Bool) (bs : Word) (answer : Bool) :
    Path (machine answer) ⟨0,d.start,tape (DistanceErase.clean d (b :: bs)) s⟩
      ((b :: bs).length+1) ⟨3,d.start+(b :: bs).length+1,output d (b :: bs) s⟩ := by
  have h := join (start_step d s b bs answer)
    (carry_path d s (b :: bs) answer 1 (by omega) (by simp))
  simpa [output,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem return_path (d : FieldDirectory.Row) (s : Tape 21) (xs : Word) (answer : Bool) :
    Path (machine answer)
      ⟨3,d.start+xs.length+1,output d xs s⟩ (xs.length+1)
      ⟨3,d.start,output d xs s⟩ := by
  have h := FieldMotion.descend (M := machine answer) (p := (3 : Fin 6))
    (s := output d xs s) ((d.start : Int)+xs.length+1) d.start (by omega) rfl (by
      intro j lo hi
      have ne : tag d j ≠ .first := by
        unfold tag
        rw [if_neg (by omega : j ≠ d.start)]
        split <;> decide
      have readtag : (read ((output d xs s) j)).1.tag = tag d j := by
        simp [output,tape,unpack,stage]
      simp [machine,readtag,ne])
  simpa [show (((d.start : Int)+xs.length+1)-d.start).toNat = xs.length+1 by omega] using h

theorem halt (d : FieldDirectory.Row) (s : Tape 21) (xs : Word) (answer : Bool) :
    Path (machine answer) ⟨3,d.start,output d xs s⟩ 1
      ⟨done answer,d.start,output d xs s⟩ := by
  have h : Path (machine answer) ⟨3,d.start,output d xs s⟩ 1
      ⟨done answer,d.start+Motion.stay.offset,output d xs s⟩ := by
    apply FieldLift.write rfl
    · simp [machine,output,tape,stage,tag,unpack]
    · intro _ _; rfl
  simpa [Motion.offset] using h

theorem call (d : FieldDirectory.Row) (s : Tape 21) (b : Bool) (bs : Word) (answer : Bool) :
    Call (machine answer) d.start (tape (DistanceErase.clean d (b :: bs)) s)
      (2*(b :: bs).length+3) answer d.start (output d (b :: bs) s) := by
  refine ⟨done answer,?_,?_⟩
  · have p := shifted d s b bs answer
    have q := return_path d s (b :: bs) answer
    have z := halt d s (b :: bs) answer
    rw [show 2*(b :: bs).length+3 = ((b :: bs).length+1)+((b :: bs).length+1)+1 by omega]
    exact join (join p q) z
  · cases answer <;> rfl

theorem data (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) (j : Int) :
    (read (output d xs s j)).2 = s j := by simp [output,tape,unpack]

theorem clean (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) (j : Int) :
    (read (output d xs s j)).1.saved = none := by simp [output,tape,unpack,stage]

theorem stop (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) :
    (read (output d xs s d.start)).1.out = none := by
  simp [output,tape,unpack,stage]

theorem bit (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) (n : Nat) (lt : n < xs.length) :
    (read (output d xs s ((d.start : Int)+n+1))).1.out = some xs[n] := by
  have before : (d.start : Int)+(n : Int)+1 < (d.start : Int)+(xs.length+1) := by omega
  have ne : (d.start : Int)+(n : Int)+1 ≠ d.start := by omega
  have lo : ¬ (d.start : Int)+(n : Int)+1 < d.start := by omega
  simp [output,tape,unpack,stage,List.getElem?_eq_getElem lt,
    before,ne,lo,
    show (((d.start : Int)+(n : Int)+1)-d.start-1).toNat = n by omega]

theorem terminator (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) :
    (read (output d xs s ((d.start : Int)+xs.length+1))).1.out = none := by
  have after : ¬ (d.start : Int)+(xs.length : Int)+1 <
      (d.start : Int)+(xs.length+1) := by omega
  simp [output,tape,unpack,stage,after,
    show (((d.start : Int)+(xs.length : Int)+1)-d.start).toNat = xs.length+1 by omega]

theorem outside (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) (j : Int)
    (h : j < d.start ∨ (d.start : Int)+xs.length+1 ≤ j) :
    (read (output d xs s j)).1.out = none := by
  rw [output,tape,unpack]
  change (stage d xs (xs.length+1) j).out = none
  rcases h with lo | hi
  · simp [stage,lo]
  · have ne : j ≠ d.start := by omega
    have lo : ¬ j < d.start := by omega
    have after : ¬ j < (d.start : Int)+(xs.length+1) := by omega
    have index : xs.length ≤ j.toNat-d.start := by omega
    simp [stage,ne,lo,after,List.getElem?_eq_none index]

/-- Projection used by the reply track of `FrameQuery`: the retained first
tag is its physical stop, absence elsewhere is blank, and either Boolean
value is an ordinary input symbol. -/
def replyCell (x : Big) : Symbol 3 :=
  let a := (read x).1
  if a.tag == .first then MenuCarry.stopCell else
    match a.out with
    | none => .blank
    | some b => .input b

theorem projected_stop (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) :
    replyCell (output d xs s d.start) = MenuCarry.stopCell := by
  simp [replyCell,output,tape,unpack,stage,tag]

theorem projected_bit (d : FieldDirectory.Row) (xs : Word) (s : Tape 21)
    (n : Nat) (lt : n < xs.length) :
    replyCell (output d xs s ((d.start : Int)+n+1)) = .input xs[n] := by
  have ne : (d.start : Int)+(n : Int)+1 ≠ d.start := by omega
  have tag_ne : (read (output d xs s ((d.start : Int)+n+1))).1.tag ≠ .first := by
    simp [output,tape,unpack,stage,tag,ne]
    split <;> decide
  simp [replyCell,tag_ne,bit d xs s n lt]

theorem projected_terminator (d : FieldDirectory.Row) (xs : Word) (s : Tape 21) :
    replyCell (output d xs s ((d.start : Int)+xs.length+1)) = .blank := by
  have ne : (d.start : Int)+(xs.length : Int)+1 ≠ d.start := by omega
  have tag_ne :
      (read (output d xs s ((d.start : Int)+xs.length+1))).1.tag ≠ .first := by
    simp [output,tape,unpack,stage,tag,ne]
    split <;> decide
  simp [replyCell,tag_ne,terminator]

theorem last_le_finish (d : FieldDirectory.Row) (xs : Word)
    (len : xs.length = d.count) : d.start+xs.length ≤ finish d := by
  simpa [len,finish] using room d d.count

theorem last_eq_finish_of_one_bit (d : FieldDirectory.Row) (xs : Word)
    (len : xs.length = d.count) (one : d.width = 1) :
    d.start+xs.length = finish d := by
  simp [finish,addr,len,one]

variable (x : GameInput) (q : Fin x.states.val) (r : RegionPass.Report x.states.val)

def streamOutput := output (GameStream.row true x q) (GameQuery.hits x q r)
  (HitField.source (encodeGame x) r)

theorem stream_call (answer : Bool) :
    let N := (encodeGame x).length
    ∃ t ≤ 2*N+3, Call (machine answer) (WordAddress.start x q)
      (SuccessorStream.output x q r) t answer (WordAddress.start x q)
      (streamOutput x q r) := by
  let xs := GameQuery.hits x q r
  have pos : 0 < xs.length := by
    rw [GameQuery.length]
    exact entries_pos _
  obtain ⟨b,bs,h⟩ : ∃ b bs, xs = b :: bs := by
    cases e : xs with
    | nil => simp [e] at pos
    | cons b bs => exact ⟨b,bs,rfl⟩
  have p := call (GameStream.row true x q) (HitField.source (encodeGame x) r) b bs answer
  have fit := (SearchBounds.fits x q (w := encodeGame x) (by simp)).2
  refine ⟨2*xs.length+3,by rw [GameQuery.length]; omega,?_⟩
  have start : (GameStream.row true x q).start = WordAddress.start x q := rfl
  rw [start] at p
  simpa [streamOutput,SuccessorStream.output,xs,h] using p

theorem stream_bit (n : Nat) (lt : n < (GameQuery.hits x q r).length) :
    (read (streamOutput x q r ((WordAddress.start x q : Int)+n+1))).1.out =
      some (GameQuery.hits x q r)[n] := by
  exact bit _ _ _ n lt

theorem stream_data (j : Int) :
    (read (streamOutput x q r j)).2 = HitField.source (encodeGame x) r j := by
  exact data _ _ _ _

theorem stream_terminator :
    (read (streamOutput x q r
      ((WordAddress.start x q : Int)+(GameQuery.hits x q r).length+1))).1.out = none := by
  exact terminator _ _ _

theorem stream_projected_bit (n : Nat) (lt : n < (GameQuery.hits x q r).length) :
    replyCell (streamOutput x q r ((WordAddress.start x q : Int)+n+1)) =
      .input (GameQuery.hits x q r)[n] := by
  exact projected_bit _ _ _ n lt

theorem stream_projected_stop :
    replyCell (streamOutput x q r (WordAddress.start x q)) = MenuCarry.stopCell := by
  exact projected_stop _ _ _

theorem stream_projected_terminator :
    replyCell (streamOutput x q r
      ((WordAddress.start x q : Int)+(GameQuery.hits x q r).length+1)) = .blank := by
  exact projected_terminator _ _ _

abbrev preparedMachine (answer : Bool) :=
  DecisionSeq.follow SuccessorStream.machine (machine answer)

theorem prepared (answer : Bool) :
    let N := (encodeGame x).length
    ∃ t ≤ 22*(N+2)^3,
      Call (preparedMachine answer) (ReadoutPrefix.limit x) (DistanceStream.input x q r) t
        answer (WordAddress.start x q) (streamOutput x q r) := by
  let N := (encodeGame x).length
  obtain ⟨t,ht,p⟩ := SuccessorStream.call x q r
  obtain ⟨u,hu,g⟩ := stream_call x q r answer
  refine ⟨t+u,?_,DecisionSeq.pass p g⟩
  change t ≤ 21*(N+2)^3 at ht
  change u ≤ 2*N+3 at hu
  have small : 2*N+3 ≤ (N+2)^3 := by
    have sq : 4 ≤ (N+2)^2 := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
    have mul := Nat.mul_le_mul_right (N+2) sq
    calc
      2*N+3 ≤ 4*(N+2) := by omega
      _ ≤ (N+2)^3 := by simpa [Nat.pow_succ] using mul
  calc
    t+u ≤ 21*(N+2)^3+(N+2)^3 := Nat.add_le_add ht (Nat.le_trans hu small)
    _ = 22*(N+2)^3 := by omega

end ATL.Complexity.ResponseShift
