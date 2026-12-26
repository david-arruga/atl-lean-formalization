import ATL.Satisfiability.HintikkaOpen
import ATL.Satisfiability.HintikkaMarking

/-! Any live graph equipped with the extraction hypotheses must pass the
necessary until test used in the literal SR obstruction. -/
namespace ATL.Hintikka.Tableau.Live
open Form
variable {n : Nat} {P : Type} {f : Form (Fin n) P} {p : P}
    (L : Live f p) {C : Fin n → Prop} {a b : Form (Fin n) P}

theorem realizes_until {s : L.Vertex} (r : L.board.Realized («until» C a b) s) :
    Realizes L.kept p C a b s.val := by
  induction r with
  | @hit t h e =>
    exact .now t.property h (Classical.byContradiction fun m => e ⟨h,m⟩)
  | @step t h y next ed _ ih =>
    have u := Board.until_step y
    let o := L.board.order t
    obtain ⟨i,z⟩ := List.mem_iff_get.mp
      ((o.positive (C,«until» C a b)).mpr u.2)
    have follows (v : o.Profile) (b' : o.fires v i) :
        L.board.follows t v («until» C a b) := ⟨i,z,b'⟩
    exact .later t.property h u.1 o i z
      (fun v g => (next v (follows v g)).val)
      (fun v g => ed v (follows v g)) (fun v g => ih v (follows v g))

def Open := L.board.Finished ∧ ∃ D, L.kept D ∧ D f

theorem necessary (h : L.Open) : SurvivesUntil f p := by
  refine ⟨L.kept,h.2,L.generated,?_⟩
  intro D g C a b d
  by_cases e : D b
  · exact .now g d e
  · exact L.realizes_until (s := ⟨D,g⟩) (h.1 _ _ ⟨d,e⟩)

theorem no_open (q : Bool) (R : Live Minimality.seed q) : ¬ R.Open :=
  fun h => Minimality.eliminated q (R.necessary h)

end ATL.Hintikka.Tableau.Live
