import ATL.Encoding.ListedWire

/-! Binary ATS to binary CGS. The executable path decodes the frame once,
checks the formula suffix with the flat token scanner and copies that suffix.
The tree-producing reader serves as a specification. -/
namespace ATL.Encoding.Listed.Wire
open ScanCost GameCost

def formulaPass (x : Frame) (u : Word) :=
  syntaxPass x.players.val x.atoms.val (u.length / 3) 1 u

theorem syntax_iff (x : Frame) (u : Word) :
    answer (formulaPass x u) = true ↔ ∃ f : InputFormula x.players.val x.atoms.val,
      u = putTree f [] := by
  rw [formulaPass, syntax_eq]
  exact TreeScan.valid_iff ..

def validate (w : Word) := step (frame.run w) formulaPass

theorem validate_bound (w : Word) : Bounded w (validate w) :=
  compose (frame.bounded w) fun _ _ => syntax_bound ..

theorem validate_iff (w : Word) :
    answer (validate w) = true ↔ ∃ x, w = encode x := by
  rw [validate, answer_step, Option.any_eq_true]
  constructor
  · rintro ⟨⟨g,u⟩,hg,h⟩
    obtain ⟨f,rfl⟩ := (syntax_iff g u).mp h
    exact ⟨⟨g.players,g.atoms,g.states,g.start,g.rows,f⟩, (frame.exactRead ..).mp hg⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(prefixOf x, putTree x.formula []), frame.roundTrip ..,
      (syntax_iff ..).mpr ⟨x.formula,rfl⟩⟩

theorem validate_eq (w : Word) : answer (validate w) = (decode w).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [validate_iff, Option.isSome_iff_exists, decode_iff]

theorem attempts (w : Word) : (validate w).2 ≤ w.length + 1 :=
  total (validate_bound w)

theorem accepted_attempts (x : Source) : (validate (encode x)).2 ≤ (encode x).length := by
  have yes := (validate_iff (encode x)).mpr ⟨x,rfl⟩
  have bound := validate_bound (encode x)
  unfold Bounded at bound
  split at bound
  · rename_i h; simp [answer, h] at yes
  · omega

def finish (x : Frame) (u : Word) : Option Word :=
  let rs := (List.finRange x.states.val).map fun s => (x.rows s).run
  if rs.all Row.Report.ok then
    some (Block.positive.bits x.players ++ (Block.positive.bits x.atoms ++
      (Block.positive.bits x.states ++ ((Block.index x.states.val).bits x.start ++
      (rs.flatMap Row.Report.bits ++ u)))))
  else none

inductive Result where
  | malformed
  | invalidIntersection
  | emitted (w : Word)
  deriving DecidableEq, Repr

def run (w : Word) : Result :=
  match (frame.run w).1 with
  | none => .malformed
  | some (g,u) =>
    if answer (formulaPass g u) then
      match finish g u with
      | none => .invalidIntersection
      | some v => .emitted v
    else .malformed

theorem malformed_iff (w : Word) : run w = .malformed ↔ decode w = none := by
  have ok := validate_eq w
  rw [validate, answer_step] at ok
  unfold run
  cases h : (frame.run w).1 with
  | none => simp [h] at ok; simp [ok]
  | some a =>
    obtain ⟨g,u⟩ := a
    simp only [h, Option.any_some] at ok
    cases e : decode w <;> simp [e] at ok <;> simp [ok]
    split <;> simp

theorem run_encode (x : Source) :
    run (encode x) = match x.compile with
      | none => .invalidIntersection
      | some v => .emitted v := by
  have yes := (syntax_iff (prefixOf x) (putTree x.formula [])).mpr ⟨x.formula,rfl⟩
  unfold run encode
  rw [frame.roundTrip]
  simp only [yes, if_true]
  rfl

theorem invalid_iff (w : Word) :
    run w = .invalidIntersection ↔ ∃ x, w = encode x ∧ ¬ x.Valid := by
  constructor
  · intro h
    cases d : decode w with
    | none => rw [(malformed_iff w).mpr d] at h; contradiction
    | some x =>
      obtain rfl := (decode_iff ..).mp d
      refine ⟨x,rfl,x.rejected.mp ?_⟩
      rw [run_encode] at h
      cases e : x.compile <;> simp_all
  · rintro ⟨x,rfl,no⟩
    rw [run_encode, x.rejected.mpr no]

theorem emitted_iff (w v : Word) :
    run w = .emitted v ↔ ∃ x, w = encode x ∧ x.Valid ∧ v = encodeGame x.target := by
  constructor
  · intro h
    cases d : decode w with
    | none => rw [(malformed_iff w).mpr d] at h; contradiction
    | some x =>
      obtain rfl := (decode_iff ..).mp d
      by_cases ok : x.Valid
      · rw [run_encode, x.compiled ok] at h
        exact ⟨x,rfl,ok,(Result.emitted.inj h).symm⟩
      · rw [run_encode, x.rejected.mpr ok] at h; contradiction
  · rintro ⟨x,rfl,ok,rfl⟩
    rw [run_encode, x.compiled ok]

def check (w : Word) : Option Bool :=
  match run w with
  | .emitted v => some (modelCheck v)
  | _ => none

theorem check_iff (w : Word) :
    check w = some true ↔ ∃ (x : Source) (ok : x.Valid),
      w = encode x ∧ (x.system ok).toModel.Satisfies x.formula.decode x.start := by
  unfold check
  constructor
  · split <;> intro h
    · rename_i v e
      obtain ⟨x,rfl,ok,rfl⟩ := (emitted_iff ..).mp e
      exact ⟨x,ok,rfl,(modelCheck_encode _).mp (Option.some.inj h)⟩
    · contradiction
  · rintro ⟨x,ok,rfl,h⟩
    rw [(emitted_iff ..).mpr ⟨x,rfl,ok,rfl⟩]
    exact congrArg some ((modelCheck_encode _).mpr h)

end ATL.Encoding.Listed.Wire
