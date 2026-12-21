import ATL.Encoding.ArrivalCache

/-! Assemble a dictionary and a directory from the same list of batches.
Compute capacity arithmetically to avoid enumerating profiles for length. -/
namespace ATL.Encoding.Listed.Forward.Cache
variable (x : GameInput) {u : Nat}

def batches (fallback : Fin u) := (List.finRange x.states.val).map (batch x fallback)

def targets (bs : List (Batch x u)) :=
  List.finRange x.states.val ++ bs.flatMap Batch.destinations

theorem targets_eq (fallback : Fin u) :
    targets x (batches x fallback) = x.game.copies.map x.game.toModel.project := by
  simp only [targets,batches,List.flatMap_map,Function.comp_def,destinations_eq,
    FiniteCGS.copies,List.map_append,List.map_map,List.map_flatMap,Model.project]
  change _ = (List.finRange x.states.val).map id ++ _
  rw [List.map_id]
  rfl

theorem target_length (fallback : Fin u) :
    (targets x (batches x fallback)).length = x.game.copies.length := by
  rw [targets_eq,List.length_map]

def assemble (size : Block.Positive) (h : size.val = x.game.copies.length) :
    Shared.Table × Nat × Nat :=
  let fallback : Fin size.val := ⟨x.start.val,by
    rw [h,x.game.length_copies]
    exact Nat.lt_of_lt_of_le x.start.isLt (Nat.le_add_right ..)⟩
  let bs := batches x fallback
  let ref := Field.pack (targets x bs) ((target_length x fallback).trans h.symm)
  let dict := Field.pack (bs.map Batch.data) (by simp [bs,batches])
  (⟨x.players,x.atoms,size,x.states,fallback,ref,dict,x.formula⟩,
    (bs.map Batch.generated).sum,(bs.map Batch.reads).sum)

def capacity : Block.Positive :=
  ⟨x.states.val+x.game.transitionCount,Nat.add_pos_left x.states.property _⟩

def run := assemble x (capacity x) x.game.length_copies.symm

theorem fixed : run x = assemble x (output x).states rfl := by
  have eq : capacity x = (output x).states := Subtype.ext x.game.length_copies.symm
  exact congrArg (fun z : {u : Block.Positive // u.val = x.game.copies.length} =>
    assemble x z.val z.property) (show (⟨capacity x,x.game.length_copies.symm⟩ :
      {u : Block.Positive // u.val = x.game.copies.length}) = ⟨(output x).states,rfl⟩
        from Subtype.ext eq)

private theorem packed {α : Type} {n : Nat} {xs ys : List α} (e : xs = ys)
    (h : xs.length = n) (g : ys.length = n) : Field.pack xs h = Field.pack ys g := by
  subst ys
  rfl

theorem table (x : GameInput) : (run x).1 = Shared.pack x := by
  rw [fixed]
  have d : (batches x (Direct.first x)).map Batch.data =
      (List.finRange x.states.val).map (row x) := by
    simp only [batches,List.map_map,Function.comp_def,data_eq]
  have re : Field.pack (targets x (batches x (Direct.first x)))
      (target_length x (Direct.first x)) = project x := by
    exact (packed (targets_eq x (Direct.first x)) _ _).trans (Direct.references_eq x)
  have di : Field.pack ((batches x (Direct.first x)).map Batch.data)
      (by simp [batches]) = (row x : State x → _) := by
    exact (packed d _ _).trans (Field.pack_map _)
  let make := fun (i : Id x) (r : Id x → State x)
      (d : State x → Row x.players.val x.atoms.val x.game.copies.length) =>
    Shared.Table.mk x.players x.atoms (output x).states x.states i r d x.formula
  exact (congrArg (fun r => make (Direct.first x) r _) re).trans
    ((congrArg (make (Direct.first x) (project x)) di).trans
      (congrArg (fun i => make i (project x) (row x)) (Direct.first_eq x)))

def write (w : Word) := (decodeGame w).map fun g => Shared.encode (run g).1

theorem same (w : Word) : write w = Shared.write w := by
  simp only [write,Shared.write,table]

theorem recovered (w : Word) :
    ((write w).bind Shared.decode).map Shared.expand = (decodeGame w).map output := by
  rw [same,Shared.recovered]

end ATL.Encoding.Listed.Forward.Cache
