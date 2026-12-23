import ATL.Encoding.ArrivalCommonMarkerPipeline

/-! Explicitly tabulate the control including both buffered bits. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
open Physical Pipeline.Finite

noncomputable instance : Cover PC :=
  ⟨[.start,.first false,.first true,.second false,.second true,
    .write false false,.write false true,.write true false,.write true true,
    .back false,.back true,.done],by
    intro x
    cases x with
    | start | done => decide
    | first b | second b | back b => cases b <;> decide
    | write b c => cases b <;> cases c <;> decide⟩

structure Reading where
  core : Pipeline.Reading
  phase : Option PC
  cell : Cell

noncomputable instance : Cover Reading where
  all := applyAll (applyAll (Cover.all.map Reading.mk))
  mem := by
    rintro ⟨r,q,c⟩
    exact apply_mem (apply_mem (unary_mem _ r) q) c

def inspect (x : System) : Reading :=
  ⟨Pipeline.inspect x.core,x.phase,Physical.scan x.tape⟩

inductive Action where
  | upstream (a : Pipeline.Action)
  | startCopy
  | output (q : PC) (s d : Command)

def instruction (r : Reading) : Action :=
  match r.phase with
  | none => if Pipeline.final r.core.control then .startCopy
            else .upstream (Pipeline.instruction r.core)
  | some q =>
    let z := rule q r.core.second.hits r.cell
    .output z.1 z.2.1 z.2.2

def act (x : System) : Action → System
  | .upstream a => {x with core := Pipeline.act x.core a}
  | .startCopy => {x with phase := some .start}
  | .output q s d => store x.core ⟨q,move x.core.extras.hits s,move x.tape d⟩

theorem locality (x : System) : tick x = act x (instruction (inspect x)) := by
  obtain ⟨c,t,q⟩ := x
  cases q with
  | some q => rfl
  | none =>
    simp only [tick,instruction,inspect,Pipeline.final_eq]
    by_cases h : Pipeline.final (Pipeline.inspect c).control = true
    · erw [if_pos h,if_pos h]; rfl
    · erw [if_neg h,if_neg h,Pipeline.locality]; rfl

noncomputable def graph : List (Reading × Action) := Cover.all.map fun r => (r,instruction r)

theorem graph_iff (r : Reading) (a : Action) : (r,a) ∈ graph ↔ a = instruction r := by
  constructor
  · intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    cases eq
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨r,Cover.mem _,rfl⟩

theorem finite_control :
    ∃ (controls : List (Pipeline.Control × Option PC)) (table : List (Reading × Action)),
      (∀ c, c ∈ controls) ∧
      (∀ r, ∃ a, (r,a) ∈ table ∧ ∀ b, (r,b) ∈ table → b = a) ∧
      (∀ x, x.phase = some PC.done ↔ (inspect x).phase = some .done) ∧
      ∀ x y, tick x = y ↔ ∃ a, (inspect x,a) ∈ table ∧ act x a = y := by
  refine ⟨applyAll (Cover.all.map Prod.mk),graph,
    fun ⟨c,q⟩ => apply_mem (unary_mem Prod.mk c) q,fun r =>
    ⟨instruction r,(graph_iff ..).mpr rfl,fun _ => (graph_iff ..).mp⟩,fun _ => Iff.rfl,?_⟩
  intro x y
  rw [locality]
  constructor
  · exact fun h => ⟨_,(graph_iff ..).mpr rfl,h⟩
  · rintro ⟨a,ha,e⟩
    rwa [← (graph_iff ..).mp ha]

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
