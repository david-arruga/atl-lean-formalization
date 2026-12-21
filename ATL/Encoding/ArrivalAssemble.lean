import ATL.Encoding.ArrivalDictionary

/-! Composition of the output fields from validated slices. -/
namespace ATL.Encoding.Listed.Forward.Slices
open Block
variable (x : GameInput)

theorem totals (ss : List (State x)) :
    (ss.map (atState x)).foldr join ⟨[],0,0⟩ =
      ⟨ss.flatMap (fun s => (Wire.row _ _ _ x.atoms.property).bits (row x s)),
        (ss.map fun s => (Cache.batch x (Direct.first x) s).generated).sum,
        (ss.map fun s => (Cache.batch x (Direct.first x) s).reads).sum⟩ := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons,List.foldr_cons,ih]
    simp only [atState,Cache.data_eq,join,List.flatMap_cons,List.map_cons,List.sum_cons]

theorem dictionary :
    rows x.atoms.property (Direct.first x) x.states.val (parts x) =
      ⟨(Shared.dictionary x.players x.atoms (output x).states x.states).bits (row x),
        (Cache.run x).2.1,(Cache.run x).2.2⟩ := by
  rw [complete,totals,Cache.fixed]
  simp only [Cache.assemble,Cache.batches,List.map_map,Function.comp_def]
  rfl

def capacity (y : Input) : Positive :=
  ⟨y.keys.val + (y.rows.map fun r => entries r.menus).sum,Nat.add_pos_left y.keys.property _⟩

theorem capacity_eq : capacity (view x) = (output x).states := by
  apply Subtype.ext
  rw [states,GameBounds.count_eq]
  simp only [capacity,view,parts,List.map_map,Function.comp_def,strip]

def emit (y : Input) (u : Positive) (i : Fin u.val) : Segment :=
  let d := rows y.atoms.property i y.keys.val y.rows
  let bits := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows ++ d.bits ++ y.query
  ⟨bits,d.cells,d.reads⟩

def assemble (y : Input) := emit y (capacity y)
  ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩

private theorem fin_heq {m n : Nat} {i : Fin m} {j : Fin n} (e : m = n) (h : i.val = j.val) : HEq i j := by
  subst n
  exact heq_of_eq (Fin.ext h)

theorem assemble_eq :
    assemble (view x) =
      ⟨Shared.encode (Shared.pack x),(Cache.run x).2.1,(Cache.run x).2.2⟩ := by
  have e : assemble (view x) = emit (view x) (output x).states (Direct.first x) := by
    let f := fun z : (a : Positive) × Fin a.val => emit (view x) z.1 z.2
    apply congrArg f (a₁ := ⟨capacity (view x),
      ⟨x.start.val,Nat.lt_of_lt_of_le x.start.isLt (Nat.le_add_right ..)⟩⟩)
      (a₂ := ⟨(output x).states,Direct.first x⟩)
    apply Sigma.ext (capacity_eq x)
    exact fin_heq (congrArg Subtype.val (capacity_eq x)) rfl
  rw [e]
  have hd : rows (u := (output x).states.val) x.atoms.property (Direct.first x) x.states.val (parts x) =
      ⟨(Shared.dictionary x.players x.atoms (output x).states x.states).bits (row x),
        (Cache.run x).2.1,(Cache.run x).2.2⟩ := dictionary x
  simp only [emit,view,hd,copied]
  rw [Direct.first_eq]
  rfl

end ATL.Encoding.Listed.Forward.Slices
