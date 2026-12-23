import ATL.Encoding.RelationStackModel

/-! A model call has a fixed instruction set even when a proposal
lists a destination more than once. Count all resolution flags. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Wire.Pull.Project

def twoFlags := bitCode.prod bitCode
def threeFlags := bitCode.prod twoFlags

def selectorCode : Numbering Wire.Pull.Project.PC 31 :=
  (bitCode.sum (bitCode.sum (twoFlags.sum (twoFlags.sum (twoFlags.sum (twoFlags.sum (bitCode.sum (bitCode.sum (bitCode.sum (Numbering.fin 5)))))))))).transport
    (fun p => match p with
      | .slot a => (.inl a)
      | .back a => (.inr (.inl a))
      | .size a b => (.inr (.inr (.inl (a,b))))
      | .item a b => (.inr (.inr (.inr (.inl (a,b)))))
      | .bit a b => (.inr (.inr (.inr (.inr (.inl (a,b))))))
      | .reset a b => (.inr (.inr (.inr (.inr (.inr (.inl (a,b)))))))
      | .clear a => (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
      | .rewind a => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
      | .done a => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))
      | .load => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0)))))))))
      | .digit => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 1)))))))))
      | .field => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 2)))))))))
      | .borrow => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 3)))))))))
      | .turn => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 4))))))))))
    (fun p => match p with
      | (.inl a) => .slot a
      | (.inr (.inl a)) => .back a
      | (.inr (.inr (.inl (a,b)))) => .size a b
      | (.inr (.inr (.inr (.inl (a,b))))) => .item a b
      | (.inr (.inr (.inr (.inr (.inl (a,b)))))) => .bit a b
      | (.inr (.inr (.inr (.inr (.inr (.inl (a,b))))))) => .reset a b
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .clear a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .rewind a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))) => .done a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0))))))))) => .load
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 1))))))))) => .digit
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 2))))))))) => .field
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 3))))))))) => .borrow
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))) => .turn)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with a|a|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a|a|a|i <;> try rfl
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl)

def prepCode : Numbering Prep.Mode 33 :=
  (selectorCode.sum (Numbering.fin 2)).transport
    (fun p => match p with
      | .fetch p => (.inl p)
      | .header => (.inr 0)
      | .done => (.inr 1))
    (fun p => match p with
      | (.inl p) => .fetch p
      | (.inr 0) => .header
      | (.inr _) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|i <;> try rfl
      revert i
      decide)

def projectBatchCode : Numbering Batch.Mode 38 :=
  (selectorCode.sum (Numbering.fin 7)).transport
    (fun p => match p with
      | .transfer p => (.inl p)
      | .start => (.inr 0)
      | .length => (.inr 1)
      | .carry => (.inr 2)
      | .add => (.inr 3)
      | .returns => (.inr 4)
      | .done => (.inr 5)
      | .fault => (.inr 6))
    (fun p => match p with
      | (.inl p) => .transfer p
      | (.inr 0) => .start
      | (.inr 1) => .length
      | (.inr 2) => .carry
      | (.inr 3) => .add
      | (.inr 4) => .returns
      | (.inr 5) => .done
      | (.inr _) => .fault)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|i <;> try rfl
      revert i
      decide)

def pipeCode : Numbering Pipe.Mode 86 :=
  (prepCode.sum (layerCode.sum (projectBatchCode.sum (Numbering.fin 1)))).transport
    (fun p => match p with
      | .prepare p => (.inl p)
      | .generate p => (.inr (.inl p))
      | .project p => (.inr (.inr (.inl p)))
      | .done => (.inr (.inr (.inr 0))))
    (fun p => match p with
      | (.inl p) => .prepare p
      | (.inr (.inl p)) => .generate p
      | (.inr (.inr (.inl p))) => .project p
      | (.inr (.inr (.inr _))) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|p|p|i <;> try rfl
      revert i
      decide)

def resolveStageCode : Numbering Resolve.Stage 30 :=
  (bitCode.sum (bitCode.sum (twoFlags.sum (threeFlags.sum (twoFlags.sum (bitCode.sum (bitCode.sum (bitCode.sum (bitCode.sum (Numbering.fin 2)))))))))).transport
    (fun p => match p with
      | .player a => (.inl a)
      | .size a => (.inr (.inl a))
      | .item a b => (.inr (.inr (.inl (a,b))))
      | .bit a b c => (.inr (.inr (.inr (.inl (a,b,c)))))
      | .back a b => (.inr (.inr (.inr (.inr (.inl (a,b))))))
      | .reset a => (.inr (.inr (.inr (.inr (.inr (.inl a))))))
      | .emit a => (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
      | .sub a => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
      | .rewind a => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))))
      | .start => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0)))))))))
      | .done => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 1))))))))))
    (fun p => match p with
      | (.inl a) => .player a
      | (.inr (.inl a)) => .size a
      | (.inr (.inr (.inl (a,b)))) => .item a b
      | (.inr (.inr (.inr (.inl (a,b,c))))) => .bit a b c
      | (.inr (.inr (.inr (.inr (.inl (a,b)))))) => .back a b
      | (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .reset a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .emit a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .sub a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))) => .rewind a
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0))))))))) => .start
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with a|a|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩|a|a|a|a|i <;> try rfl
      have h : i = 0 ∨ i = 1 := by revert i; decide
      rcases h with rfl|rfl <;> rfl)

def gradeCode : Numbering Resolve.Grade 3 where
  encode
    | .zero => 0
    | .one => 1
    | .many => 2
  decode i := match i.val with
    | 0 => .zero
    | 1 => .one
    | _ => .many
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def resolveFlagsCode : Numbering Resolve.Flags 6 :=
  (bitCode.prod gradeCode).transport (fun p => (p.valid,p.grade))
    (fun z => ⟨z.1,z.2⟩) (fun _ => rfl) (fun _ => rfl)

def resolveCode : Numbering Resolve.CPU 180 := resolveStageCode.prod resolveFlagsCode

def modelCode : Numbering Model.Mode 327 :=
  (gaugeCode.sum (prepCode.sum (pipeCode.sum (resolveCode.sum (Numbering.fin 18))))).transport
    (fun p => match p with
      | .gauge p => (.inl p)
      | .cut p => (.inr (.inl p))
      | .pipe p => (.inr (.inr (.inl p)))
      | .resolve p => (.inr (.inr (.inr (.inl p))))
      | .players => (.inr (.inr (.inr (.inr 0))))
      | .atoms => (.inr (.inr (.inr (.inr 1))))
      | .states => (.inr (.inr (.inr (.inr 2))))
      | .point => (.inr (.inr (.inr (.inr 3))))
      | .restore => (.inr (.inr (.inr (.inr 4))))
      | .loop => (.inr (.inr (.inr (.inr 5))))
      | .labels => (.inr (.inr (.inr (.inr 6))))
      | .back => (.inr (.inr (.inr (.inr 7))))
      | .count => (.inr (.inr (.inr (.inr 8))))
      | .reset => (.inr (.inr (.inr (.inr 9))))
      | .menus => (.inr (.inr (.inr (.inr 10))))
      | .arities => (.inr (.inr (.inr (.inr 11))))
      | .write => (.inr (.inr (.inr (.inr 12))))
      | .flip => (.inr (.inr (.inr (.inr 13))))
      | .erase => (.inr (.inr (.inr (.inr 14))))
      | .reverse => (.inr (.inr (.inr (.inr 15))))
      | .done => (.inr (.inr (.inr (.inr 16))))
      | .fault => (.inr (.inr (.inr (.inr 17)))))
    (fun p => match p with
      | (.inl p) => .gauge p
      | (.inr (.inl p)) => .cut p
      | (.inr (.inr (.inl p))) => .pipe p
      | (.inr (.inr (.inr (.inl p)))) => .resolve p
      | (.inr (.inr (.inr (.inr 0)))) => .players
      | (.inr (.inr (.inr (.inr 1)))) => .atoms
      | (.inr (.inr (.inr (.inr 2)))) => .states
      | (.inr (.inr (.inr (.inr 3)))) => .point
      | (.inr (.inr (.inr (.inr 4)))) => .restore
      | (.inr (.inr (.inr (.inr 5)))) => .loop
      | (.inr (.inr (.inr (.inr 6)))) => .labels
      | (.inr (.inr (.inr (.inr 7)))) => .back
      | (.inr (.inr (.inr (.inr 8)))) => .count
      | (.inr (.inr (.inr (.inr 9)))) => .reset
      | (.inr (.inr (.inr (.inr 10)))) => .menus
      | (.inr (.inr (.inr (.inr 11)))) => .arities
      | (.inr (.inr (.inr (.inr 12)))) => .write
      | (.inr (.inr (.inr (.inr 13)))) => .flip
      | (.inr (.inr (.inr (.inr 14)))) => .erase
      | (.inr (.inr (.inr (.inr 15)))) => .reverse
      | (.inr (.inr (.inr (.inr 16)))) => .done
      | (.inr (.inr (.inr (.inr _)))) => .fault)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with p|p|p|p|i <;> try rfl
      revert i
      decide)

end ATL.Encoding.Listed.Relation.StackSweep
