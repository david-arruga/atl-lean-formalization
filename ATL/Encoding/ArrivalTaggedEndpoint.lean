import ATL.Encoding.ArrivalTaggedRows

/-! Complete dictionary emission with tagged binary profiles. -/
namespace ATL.Encoding.Listed.Forward.Tags
open Slices Wire.Pull.Header

structure Work where
  generatedBits : Nat
  inspectedBits : Nat
  tagBits : Nat
  carryVisits : Nat
  deriving Repr, DecidableEq

def assemble (y : Input) : Word × Work :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let d := rows u.val (build y.keys.val) y.rows
  let bits := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows ++ d.out.bits ++ y.query
  (bits,⟨d.out.cells,d.out.reads,d.digits,d.next.visits⟩)

theorem exact_result (y : Input) :
    assemble y = ((ActionBits.assemble y).bits,
      ⟨(ActionBits.assemble y).cells,(ActionBits.assemble y).reads,
        volume y.rows * indexWidth (capacity y).val,(build (capacity y).val).visits⟩) := by
  let i : Fin (capacity y).val :=
    ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  have h := rows_eq y.atoms.property i y.keys.val y.rows (Nat.le_refl _)
  rw [assemble,h]
  rfl

def report (w : Word) : Option Word × Work :=
  match parse w with
  | none => (none,⟨0,0,0,0⟩)
  | some y =>
    let t := assemble y
    (some t.1,t.2)

theorem same (w : Word) : (report w).1 = (Slices.report w).1 := by
  rw [← ActionBits.erase,report,ActionBits.report]
  cases parse w <;> simp only [exact_result]

theorem exact_tags (x : GameInput) :
    let t := (report (encodeGame x)).2
    let u := x.states.val + x.game.transitionCount
    t.tagBits = x.game.transitionCount * indexWidth u ∧
    t.carryVisits + ones (build u).digits = 2*u := by
  have v : volume (parts x) = x.game.transitionCount := by
    simp only [volume,parts,List.map_map,Function.comp_def,strip,GameBounds.count_eq]
  rw [report,parse_eq,decodeGame_encode]
  simp only [Option.map_some,exact_result,capacity_eq,states,visits_exact]
  exact ⟨congrArg (fun m => m * indexWidth _) v,trivial⟩

theorem limits (w : Word) :
    let t := (report w).2
    t.generatedBits ≤ w.length^2 ∧ t.inspectedBits ≤ w.length^3 ∧
    t.tagBits ≤ w.length^2 ∧ t.carryVisits ≤ 2*w.length := by
  have h := ActionBits.bounds w
  have a : (report w).2.generatedBits = (ActionBits.report w).2.1 ∧
      (report w).2.inspectedBits = (ActionBits.report w).2.2 := by
    rw [report,ActionBits.report]
    cases parse w <;> simp only [exact_result,and_self]
  rw [← a.1,← a.2] at h
  refine ⟨h.1,h.2,?_⟩
  cases e : decodeGame w with
  | none => simp [report,parse_eq,e]
  | some x =>
    rw [(decodeGame_iff ..).mp e]
    obtain ⟨size,carry⟩ := exact_tags x
    have j := GameBounds.joint x
    have wid := Nat.log2_le_self (x.states.val + x.game.transitionCount - 1)
    rw [size,Nat.pow_two]
    exact ⟨Nat.mul_le_mul (by omega) (by unfold indexWidth; omega),by omega⟩

theorem output (w : Word) :
    (report w).1 = Shared.write w ∧
    (∀ v, (report w).1 = some v → v.length ≤ 9*w.length^3) ∧
    (((report w).1.bind Shared.decode).map Shared.expand = (decodeGame w).map Forward.output) := by
  rw [same]
  exact ⟨by rw [equivalence,Cache.erase],(costs w).2.2.2,by
    rw [equivalence,Cache.erase,Shared.recovered]⟩

end ATL.Encoding.Listed.Forward.Tags
