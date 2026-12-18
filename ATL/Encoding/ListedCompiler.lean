import ATL.Encoding.ListedCost
import ATL.Model.Bisimulation

/-! A checked compiler from typed, listed ATS inputs to canonical binary
pointed CGSs. The input supplies labels and proposals, never a successor. -/
namespace ATL.Encoding.Listed
open Block

structure Source where
  players : Positive
  atoms : Positive
  states : Positive
  start : Fin states.val
  rows : Fin states.val → Row players.val atoms.val states.val
  formula : InputFormula players.val atoms.val

namespace Source
variable (x : Source)

def Valid := ∀ s, (x.rows s).Valid

def target : GameInput where
  players := x.players
  atoms := x.atoms
  states := x.states
  start := x.start
  rows s := (x.rows s).compiled s
  formula := x.formula

/-- Independently interpret the listed proposals using any function f
meeting their intersection specification. The compiler never receives f. -/
def interpretation (f : (s : Fin x.states.val) → (x.rows s).Profile → Fin x.states.val)
    (spec : ∀ s j t, (x.rows s).common j t ↔ t = f s j) :
    IndexedATS (Fin x.players.val) (Fin x.states.val) (Fin x.atoms.val) where
  Choice s a := Fin ((x.rows s).menus a).val
  available s a := ⟨⟨0, (x.rows s).positive a⟩⟩
  allows s := (x.rows s).allows
  resolve := f
  singleton := spec
  label s a := (x.rows s).labels[a.val] = true

def system (ok : x.Valid) :=
  x.interpretation (fun s => (x.rows s).target s) (fun s => (x.rows s).singleton (ok s) s)

/-- Even an independently supplied function satisfying the intersection
specification must return these same successors. -/
theorem target_unique (ok : x.Valid) (s : Fin x.states.val)
    (f : (x.rows s).Profile → Fin x.states.val)
    (spec : ∀ j t, (x.rows s).common j t ↔ t = f j) :
    f = (x.rows s).target s := by
  funext j
  exact ((x.rows s).singleton (ok s) s j _).mp ((spec j _).mpr rfl)

theorem same_model (ok : x.Valid) :
    (x.system ok).toModel = x.target.game.toModel := rfl

theorem covers (ok : x.Valid) :
    (x.system ok).toModel.AlternatingBisimulation x.target.game.toModel Eq := by
  rw [same_model]
  constructor
  · intro s t e p; cases e; rfl
  · intro s t e C m; cases e; exact ⟨m, fun t ht => ⟨t, ht, rfl⟩⟩
  · intro s t e C m; cases e; exact ⟨m, fun t ht => ⟨t, ht, rfl⟩⟩

def reports := (List.finRange x.states.val).map fun s => (x.rows s).run

def compile : Option Word :=
  let rs := x.reports
  if rs.all Row.Report.ok then
    some (positive.bits x.players ++ (positive.bits x.atoms ++ (positive.bits x.states ++
      ((index x.states.val).bits x.start ++ (rs.flatMap Row.Report.bits ++ putTree x.formula [])))))
  else none

theorem valid_iff : x.reports.all Row.Report.ok = true ↔ x.Valid := by
  simp only [reports, List.all_eq_true, List.forall_mem_map, List.mem_finRange, forall_const,
    Row.run_ok, Valid]

theorem compiled (ok : x.Valid) : x.compile = some (encodeGame x.target) := by
  rw [compile, if_pos (x.valid_iff.mpr ok)]
  have rows : x.reports.flatMap Row.Report.bits =
      ((rowBlock x.players.val x.atoms.val x.states.val).seq x.states.val).bits x.target.rows := by
    unfold target
    dsimp only
    rw [reports, List.flatMap_map, seq_bits]
    have eq : (fun s => (x.rows s).run.bits) = (fun s => (x.target.rows s).bits) :=
      funext fun s => (x.rows s).run_bits (ok s) s
    exact congrArg (fun f => (List.finRange x.states.val).flatMap f) eq
  rw [rows]
  rfl

theorem rejected : x.compile = none ↔ ¬ x.Valid := by
  unfold compile
  dsimp only
  split
  · rename_i h; simp [x.valid_iff.mp h]
  · rename_i h; exact iff_of_true rfl (fun ok => h (x.valid_iff.mpr ok))

theorem decode_compiled (ok : x.Valid) :
    x.compile.bind decodeGame = some x.target := by
  rw [x.compiled ok, Option.bind_some, decodeGame_encode]

theorem check_compiled (ok : x.Valid) :
    x.compile.map modelCheck = some true ↔
      (x.system ok).toModel.Satisfies x.formula.decode x.start := by
  rw [x.compiled ok, Option.map_some, Option.some.injEq, modelCheck_encode]
  rfl

theorem faithful (f : (s : Fin x.states.val) → (x.rows s).Profile → Fin x.states.val)
    (spec : ∀ s j t, (x.rows s).common j t ↔ t = f s j) :
    ∃ w, x.compile = some w ∧ decodeGame w = some x.target ∧
      (x.interpretation f spec).toModel = x.target.game.toModel ∧
      (modelCheck w = true ↔ (x.interpretation f spec).toModel.Satisfies
        x.formula.decode x.start) := by
  have ok : x.Valid := fun s j => ⟨f s j, spec s j⟩
  have eq : f = (fun s => (x.rows s).target s) :=
    funext fun s => x.target_unique ok s (f s) (spec s)
  subst f
  exact ⟨_, x.compiled ok, decodeGame_encode _, rfl, modelCheck_encode _⟩

end Source
end ATL.Encoding.Listed
