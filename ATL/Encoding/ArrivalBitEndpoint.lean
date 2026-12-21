import ATL.Encoding.ArrivalBitRows

/-! Writer with explicit action-bit comparisons. These figures do not
include the representation of the counters, list links or storage heads. -/
namespace ATL.Encoding.Listed.Forward.ActionBits
open Slices

def assemble (y : Input) : Segment :=
  let u := capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let d := rows y.atoms.property i y.keys.val y.rows
  let bits := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val y.rows ++ d.bits ++ y.query
  ⟨bits,d.cells,d.reads⟩

theorem same (y : Input) : (assemble y).bits = (Slices.assemble y).bits := by
  simp only [assemble,Slices.assemble,emit,same_rows]

theorem valid (x : GameInput) :
    let t := assemble (view x)
    t.cells ≤ x.game.transitionCount*(encodeGame x).length ∧
    t.reads ≤ (encodeGame x).length*t.cells := by
  have fit (r) (h : r ∈ parts x) : choices r.menus ≤ (encodeGame x).length := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    have e := Direct.choices_fit x s
    simp only [choices,arity] at e
    exact e
  let i : Fin (capacity (view x)).val :=
    ⟨x.start.val,Nat.lt_of_lt_of_le x.start.isLt (Nat.le_add_right ..)⟩
  have h := aggregate x.atoms.property i x.states.val _ (parts x) fit
  have count : ((parts x).map fun r => entries r.menus).sum = x.game.transitionCount := by
    simp only [parts,List.map_map,Function.comp_def,strip,GameBounds.count_eq]
  rw [count] at h
  exact h

def report (w : Word) : Option Word × Nat × Nat :=
  match parse w with
  | none => (none,0,0)
  | some y =>
    let t := assemble y
    (some t.bits,t.cells,t.reads)

theorem erase (w : Word) : (report w).1 = (Slices.report w).1 := by
  rw [report,Slices.report]
  cases parse w <;> simp only [same]

theorem bounds (w : Word) :
    (report w).2.1 ≤ w.length^2 ∧ (report w).2.2 ≤ w.length^3 := by
  rw [report,parse_eq]
  cases h : decodeGame w with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some x =>
    have f := (GameBounds.decoded h).transitions
    rw [(decodeGame_iff ..).mp h] at f ⊢
    obtain ⟨a,b⟩ := valid x
    have l := Nat.le_trans a (Nat.mul_le_mul_right _ f)
    rw [Nat.pow_succ _ 2,Nat.pow_two,Nat.mul_comm (_ * _)]
    exact ⟨l,Nat.le_trans b (Nat.mul_le_mul_left _ l)⟩

theorem all_words (w : Word) :
    (GameCost.scan w).2 ≤ w.length+1 ∧
    (report w).2.1 ≤ w.length^2 ∧ (report w).2.2 ≤ w.length^3 ∧
    (∀ v, (report w).1 = some v → v.length ≤ 9*w.length^3) ∧
    (((report w).1.bind Shared.decode).map Shared.expand = (decodeGame w).map output) := by
  rw [erase]
  exact ⟨(costs w).1,(bounds w).1,(bounds w).2,(costs w).2.2.2,by
    rw [equivalence,Cache.erase,Shared.recovered]⟩

end ATL.Encoding.Listed.Forward.ActionBits
