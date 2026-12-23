import ATL.Encoding.RelationStackBinary

/-! The two finite controls used to generate the initial matrix.
Numberings cover every instruction position, including unreachable
positions and the two final states. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def labelCode : Numbering LabelWriter.PC 110 :=
  (Numbering.unit.sum ((bitCode.prod (bitCode.prod (Numbering.fin 24))).sum
    ((Numbering.fin 3).sum (Numbering.unit.sum
    ((Numbering.fin 4).sum ((Numbering.fin 4).sum
    Numbering.unit)))))).transport
    (fun p => match p with
      | .read => (.inl ())
      | .pair a b i => (.inr (.inl (a,b,i)))
      | .unit i => (.inr (.inr (.inl i)))
      | .restore => (.inr (.inr (.inr (.inl ()))))
      | .conj i => (.inr (.inr (.inr (.inr (.inl i)))))
      | .store i => (.inr (.inr (.inr (.inr (.inr (.inl i))))))
      | .done => (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
    (fun v => match v with
      | (.inl ()) => .read
      | (.inr (.inl (a,b,i))) => .pair a b i
      | (.inr (.inr (.inl i))) => .unit i
      | (.inr (.inr (.inr (.inl ())))) => .restore
      | (.inr (.inr (.inr (.inr (.inl i))))) => .conj i
      | (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => .store i
      | (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with ⟨⟩|⟨a,b,i⟩|i|⟨⟩|i|i|⟨⟩ <;> rfl)

def seedCode : Numbering Seed.PC 127 :=
  (Numbering.unit.sum (Numbering.unit.sum
    (Numbering.unit.sum (Numbering.unit.sum
    (labelCode.sum (bitCode.sum (bitCode.sum
    (bitCode.sum (bitCode.sum ((Numbering.fin 4).sum
    Numbering.unit)))))))))).transport
    (fun p => match p with
      | .start => (.inl ())
      | .width => (.inr (.inl ()))
      | .row => (.inr (.inr (.inl ())))
      | .col => (.inr (.inr (.inr (.inl ()))))
      | .cell p => (.inr (.inr (.inr (.inr (.inl p)))))
      | .advance b => (.inr (.inr (.inr (.inr (.inr (.inl b))))))
      | .restore b => (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))
      | .rewind b => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))))
      | .count b => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))))
      | .barrier i => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))))
      | .done => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))))
    (fun v => match v with
      | (.inl ()) => .start
      | (.inr (.inl ())) => .width
      | (.inr (.inr (.inl ()))) => .row
      | (.inr (.inr (.inr (.inl ())))) => .col
      | (.inr (.inr (.inr (.inr (.inl p))))) => .cell p
      | (.inr (.inr (.inr (.inr (.inr (.inl b)))))) => .advance b
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))) => .restore b
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))) => .rewind b
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))))) => .count b
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) => .barrier i
      | (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))) => .done)
    (by intro p; cases p <;> rfl)
    (by
      intro v
      rcases v with ⟨⟩|⟨⟩|⟨⟩|⟨⟩|i|i|i|i|i|i|⟨⟩ <;> rfl)


end ATL.Encoding.Listed.Relation.StackSweep
