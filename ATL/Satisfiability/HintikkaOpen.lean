import ATL.Satisfiability.HintikkaExtraction
import ATL.Satisfiability.HintikkaBound

/-! A sufficient terminal-graph interface for the open-to-positional
direction of GS09 Theorem 5.37. The negative grand case uses the
empty-coalition dual, consistently with the alpha rule. -/
namespace ATL.Hintikka.Tableau
open Form
variable {n : Nat} {P : Type} {f : Form (Fin n) P} {p : P}

structure Live (f : Form (Fin n) P) (p : P) where
  kept : Label n P → Prop
  generated : ∀ D, kept D → Generated f p D
  valid : ∀ D, kept D → consistent D
  order : ∀ D, kept D → Order D
  total : ∀ D h (v : (order D h).Profile), ∃ E, kept E ∧ SR p ((order D h).prestate p v) E

namespace Live
variable (L : Live f p)

abbrev Vertex := {D // L.kept D}

def board : Board n P L.Vertex where
  p := p
  label := Subtype.val
  order D := L.order _ D.property
  positive D := by
    have r := L.generated _ D.property
    obtain ⟨d,k⟩ := D
    cases r with
    | initial a | step _ _ _ _ a => exact (L.order d k).width_pos a
  valid D := L.valid _ D.property
  saturated D := by
    cases L.generated _ D.property with
    | initial a | step _ _ _ _ a => exact sr_closed a
  total D v := by
    obtain ⟨E,k,h⟩ := L.total _ D.property v
    exact ⟨⟨E,k⟩,h⟩

theorem finite_vertices :
    ∃ l : List L.Vertex, l.length ≤ 2 ^ (11 * size f + 9) ∧ ∀ D, D ∈ l := by
  classical
  obtain ⟨xs,b,h⟩ := common_bound f p
  let select (D : Label n P) : Option L.Vertex :=
    if e : L.kept D then some ⟨D,e⟩ else none
  refine ⟨xs.filterMap select,Nat.le_trans (List.length_filterMap_le ..) b,?_⟩
  rintro ⟨D,k⟩
  exact List.mem_filterMap.mpr ⟨D,h D (.inl (L.generated _ k)),by simp [select,k]⟩

theorem schedule (done : L.board.Finished) :
    Nonempty (L.board.Cycle (vocabulary f p).length) := by
  obtain ⟨r⟩ := Board.ranked done
  let jobs := f :: vocabulary f p
  refine ⟨⟨r,jobs.get,?_⟩⟩
  intro s g e
  have m : g ∈ vocabulary f p := bounded (L.generated _ s.property) g e
  exact List.mem_iff_get.mp (show g ∈ jobs from .tail _ m)

abbrev Carrier := L.Vertex × Fin ((vocabulary f p).length+1)

theorem extraction (done : L.board.Finished) (root : ∃ D, L.kept D ∧ D f) :
    ∃ (M : Model (Fin n) L.Carrier P) (s : L.Carrier),
      (∀ z a, ∃ d : Nat, 0 < d ∧ M.Action z a = Fin d) ∧
      M.SatisfiesPositional (core f) s := by
  obtain ⟨R⟩ := L.schedule done
  obtain ⟨D,h,a⟩ := root
  let z : L.Carrier := (⟨D,h⟩,0)
  exact ⟨expand R.game (Board.Cycle.labels L.board _),z,
    fun y _ => ⟨_,L.board.positive y.1,rfl⟩,R.positional (z := z) a⟩

end Live
end ATL.Hintikka.Tableau
