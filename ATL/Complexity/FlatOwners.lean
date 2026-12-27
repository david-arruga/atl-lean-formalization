import ATL.Complexity.FlatTogether

/-! Transport each mask through a faithful enumeration of the support. All actual players must have a representative. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} (M : Model (Fin n) S (Fin p))

def owner (σ : Fin k → Fin n) (u : Word) := Formula.imagePlayers σ (member u)

theorem ownerGrand (e : ¬ f.decode.HasOutsider σ) {u : Word} (g : grand k p (tree f) u) :
    ∀ b, owner σ u b := by
  intro b
  apply Classical.byContradiction
  exact fun h => e ⟨b,fun i a l => h ⟨i,g i ((named_eq ..).mpr a),l⟩⟩

theorem member_owner (h : f.decode.Faithful σ) {u : Word} (a : u ∈ windows f [])
    (m : modal u) {i : Fin k} (b : f.decode.support i) :
    owner σ u (σ i) ↔ member u i := by
  refine ⟨?_,fun c => ⟨i,c,rfl⟩⟩
  rintro ⟨j,c,t⟩
  rwa [← h j i (included a m c) b t]

theorem shared (h : f.decode.Faithful σ) {u v y : Word} (a : u ∈ windows f [])
    (b : v ∈ windows f []) (m : modal u) (l : modal v) (g : elect k y u) (d : elect k y v)
    {i : Fin n} (s : owner σ u i) (t : owner σ v i) : u = v := by
  obtain ⟨j,c,rfl⟩ := s
  exact unique a b ((g j c).symm.trans (d j ((member_owner h b l (included a m c)).mp t)))

theorem strategic (s : S) {u : Word} (a : u ∈ windows f []) (m : modal u) :
    means σ M s u ↔ M.cpre (owner σ u) (fun t => means σ M t (body k u)) s := by
  obtain ⟨c,g,r,rfl,_⟩ := nextWindow a m
  simp only [body_eq,owner,member_eq,means_eq,InputFormula.decode,Formula.renamePlayers,
    Model.satisfies_next_iff_cpre]

end ATL.Complexity.FlatSAT
