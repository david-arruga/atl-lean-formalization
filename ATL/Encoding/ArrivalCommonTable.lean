import ATL.Encoding.ArrivalCommonLocality

/-! A finite transition graph with an input-independent domain. This is
a witness for tabulation. The executable step evaluates the same rule
directly and does not construct an exponential table at run time. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline
open Physical Complexity Finite

noncomputable instance : Cover (Symbol 0) := ⟨[.blank,.input true,.input false],by
  intro x; cases x with
  | blank => simp
  | input b => cases b <;> simp
  | work i => exact Fin.elim0 i⟩

noncomputable instance : Cover Control where
  all := applyAll (applyAll (Cover.all.map Control.mk))
  mem := by
    rintro ⟨g,e,w⟩
    exact apply_mem (apply_mem (unary_mem _ g) e) w

noncomputable instance : Cover Reading where
  all := applyAll (applyAll (applyAll (Cover.all.map Reading.mk)))
  mem := by
    rintro ⟨c,i,e,w⟩
    exact apply_mem (apply_mem (apply_mem (unary_mem _ c) i) e) w

noncomputable def graph : List (Reading × Action) := Cover.all.map fun r => (r,instruction r)

theorem graph_iff (r : Reading) (a : Action) :
    (r,a) ∈ graph ↔ a = instruction r := by
  constructor
  · intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    cases eq
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨r,Cover.mem _,rfl⟩

theorem finite_control :
    ∃ (controls : List Control) (table : List (Reading × Action)),
      (∀ c, c ∈ controls) ∧
      (∀ r, ∃ a, (r,a) ∈ table ∧ ∀ b, (r,b) ∈ table → b = a) ∧
      (∀ x, halted x = final (inspect x).control) ∧
      ∀ x y, tick x = y ↔ ∃ a, (inspect x,a) ∈ table ∧ act x a = y := by
  refine ⟨Cover.all,graph,Cover.mem,fun r =>
    ⟨instruction r,(graph_iff ..).mpr rfl,fun _ => (graph_iff ..).mp⟩,final_eq,?_⟩
  intro x y
  rw [locality]
  constructor
  · exact fun h => ⟨_,(graph_iff ..).mpr rfl,h⟩
  · rintro ⟨a,ha,e⟩
    rwa [← (graph_iff ..).mp ha]

end ATL.Encoding.Listed.Forward.Common.Pipeline
