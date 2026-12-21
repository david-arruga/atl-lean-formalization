import ATL.Encoding.ArrivalPrepare

/-! Feed the second pass directly to the sequential dictionary writer. -/
namespace ATL.Encoding.Listed.Forward.Generate
open Wire.Pull.Header Slices
variable {k p : Nat}

def directory (u : Nat) : Counter → List (Prepared k p) → Tape.Result
  | c, [] => ⟨⟨⟨[],0,0⟩,c,0⟩,0,0⟩
  | c, r::rs =>
    let t := Tape.usingCache u c r.row r.layer.words
    let l := directory u t.block.next rs
    ⟨⟨join t.block.out l.block.out,l.block.next,t.block.digits+l.block.digits⟩,
      t.written+l.written,t.visits+l.visits⟩

theorem directory_eq (u : Nat) (c : Counter) (rs : List (Part k p)) :
    directory u c (rs.map prepare) = Tape.directory u c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,directory,prepare,words,ih,Tape.directory,Tape.render]

def emit (y : Ready) (u : Block.Positive) (i : Fin u.val) : (Word × Tags.Work) × Nat × Nat :=
  let r := directory u.val (build y.keys.val) y.batches
  let d := r.block
  let bits := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val (y.batches.map Prepared.row) ++
      d.out.bits ++ y.query
  ((bits,⟨d.out.cells,d.out.reads,d.digits,d.next.visits⟩),r.written,r.visits)

def assemble (y : Ready) := emit y (capacity y)
  ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩

theorem assemble_eq (y : Input) : assemble (ready y) = Tape.assemble y := by
  have aux (u : Block.Positive) (h : u = Slices.capacity y) (i : Fin u.val)
      (e : i.val = y.start.val) : emit (ready y) u i = Tape.assemble y := by
    subst u
    have eq : i = ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩ :=
      Fin.ext e
    rw [eq]
    have rows : (y.rows.map prepare).map Prepared.row = y.rows := by
      simp [Function.comp_def,prepare]
    simp only [emit,ready,rows,directory_eq,Tape.assemble]
  exact aux _ (capacity_eq y) _ rfl

end ATL.Encoding.Listed.Forward.Generate
