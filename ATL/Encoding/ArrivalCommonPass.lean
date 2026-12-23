import ATL.Encoding.ArrivalCommonWire

/-! Semantic boundary for the physical common-row pass.  The input is
the actual ordinary row word.  A successful call consumes exactly one row,
keeps the remaining suffix and prepends the compact row to an arbitrary
existing output.  No time claim is made in this file. -/
namespace ATL.Encoding.Listed.Forward.Common.RowPass
open ATL.Encoding.Listed
variable {k p u : Nat}

def inputField (k p u : Nat) (hp : 0 < p) : Field (Row k p u) :=
  Wire.row k p u hp

def outputField (k p u : Nat) (hp : 0 < p) : Field (Entry k p u) :=
  field k p u hp

def run (k p u : Nat) (hp : 0 < p) (input output : Word) : Option (Word × Word) :=
  ((inputField k p u hp).run input).1.map fun (r, suffix) =>
    (suffix, (outputField k p u hp).bits (pack r) ++ output)

def runList (k p u : Nat) (hp : 0 < p) :
    List (Row k p u) → Word → Word → Option (Word × Word)
  | [], input, output => some (input, output)
  | _ :: rows, input, output => do
      let (suffix, emitted) ← run k p u hp input output
      runList k p u hp rows suffix emitted

def tableRows (d : Bare.Table) : List (Row d.players.val d.atoms.val d.states.val) :=
  (List.finRange d.keys.val).map d.dict

theorem table_input (d : Bare.Table) :
    (Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict =
      (tableRows d).flatMap fun r =>
        (inputField d.players.val d.atoms.val d.states.val d.atoms.property).bits r := by
  simp [Shared.dictionary, tableRows, inputField, Field.directory, List.flatMap_map]

theorem exact (r : Row k p u) (hp : 0 < p) (suffix output : Word) :
    run k p u hp ((inputField k p u hp).bits r ++ suffix) output =
      some (suffix, (outputField k p u hp).bits (pack r) ++ output) := by
  simp [run, Field.roundTrip]

theorem exact_list (rows : List (Row k p u)) (hp : 0 < p)
    (suffix output : Word) :
    runList k p u hp rows
      ((rows.flatMap fun r => (inputField k p u hp).bits r) ++ suffix) output =
      some (suffix,
        (rows.reverse.flatMap fun r => (outputField k p u hp).bits (pack r)) ++ output) := by
  induction rows generalizing output with
  | nil => simp [runList]
  | cons r rows ih =>
    simp only [List.flatMap_cons, runList]
    rw [List.append_assoc, exact]
    change runList k p u hp rows
      ((rows.flatMap fun q => (inputField k p u hp).bits q) ++ suffix)
      ((outputField k p u hp).bits (pack r) ++ output) = _
    simpa only [Option.bind_some, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc] using ih ((outputField k p u hp).bits (pack r) ++ output)

theorem exact_dictionary (d : Bare.Table) (suffix output : Word) :
    runList d.players.val d.atoms.val d.states.val d.atoms.property (tableRows d)
      ((Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict ++ suffix) output =
      some (suffix, ((tableRows d).reverse.flatMap fun r =>
        (outputField d.players.val d.atoms.val d.states.val d.atoms.property).bits
          (pack r)) ++ output) := by
  rw [table_input]
  exact exact_list (tableRows d) d.atoms.property suffix output

theorem selected_singleton (r : Row k p u) (a : Fin k)
    (h : select r = some a) : (r.moves a).length = 1 := by
  unfold select at h
  have hit := List.find?_some h
  exact beq_iff_eq.mp hit

theorem selected_targets (r : Row k p u) (a : Fin k)
    (h : select r = some a) :
    (pack r).targets = (r.moves a).head (List.ne_nil_of_length_pos (r.positive a)) := by
  simp [pack, h]

theorem selected_slots (r : Row k p u) (a : Fin k)
    (h : select r = some a) :
    (pack r).slots = fun b => if (r.moves b).length = 1 then [] else r.moves b := by
  funext b
  simp [pack, h]

theorem no_singleton_select (r : Row k p u)
    (h : ∀ a, (r.moves a).length ≠ 1) : select r = none := by
  apply List.find?_eq_none.mpr
  intro a _ hit
  exact h a (beq_iff_eq.mp hit)

theorem no_singleton_pack (r : Row k p u)
    (h : ∀ a, (r.moves a).length ≠ 1) :
    (pack r).targets = [] ∧ (pack r).slots = r.moves := by
  have none := no_singleton_select r h
  constructor
  · simp [pack, none]
  · funext a
    simp [pack, h a]

theorem no_singleton_exact (r : Row k p u) (hp : 0 < p) (suffix output : Word)
    (h : ∀ a, (r.moves a).length ≠ 1) :
    run k p u hp ((inputField k p u hp).bits r ++ suffix) output =
      some (suffix, (outputField k p u hp).bits
        ⟨r.labels, [], r.moves⟩ ++ output) := by
  rw [exact]
  have none := no_singleton_select r h
  simp [pack, none, h]

end ATL.Encoding.Listed.Forward.Common.RowPass
