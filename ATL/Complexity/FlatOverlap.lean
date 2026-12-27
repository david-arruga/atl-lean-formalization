import ATL.Complexity.FlatSense

/-! Any two simultaneous positive demands sharing an actual player have the same occurrence address. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable {f : Tree k p} {σ : Fin k → Fin n}

theorem included {u : Word} (h : u ∈ windows f []) (m : maskTag u)
    {i : Fin k} (a : member u i) : f.decode.support i := by
  apply (named_eq f [] i).mp
  intro b
  exact (allWindows _ f []).mp b u h m a

theorem member_owner (h : f.decode.Faithful σ) {u : Word} (a : u ∈ windows f [])
    (m : maskTag u) {i : Fin k} (b : f.decode.support i) :
    owner σ u (σ i) ↔ member u i := by
  refine ⟨?_,fun c => ⟨i,c,rfl⟩⟩
  rintro ⟨j,c,t⟩
  rwa [← h j i (included a m c) b t]

theorem shared (h : f.decode.Faithful σ) {u v y : Word} (a : u ∈ windows f [])
    (b : v ∈ windows f []) (m : maskTag u) (l : maskTag v) (g : elect k y u) (d : elect k y v)
    {i : Fin n} (s : owner σ u i) (t : owner σ v i) : u = v := by
  obtain ⟨j,c,rfl⟩ := s
  exact unique a b ((g j c).symm.trans (d j ((member_owner h b l (included a m c)).mp t)))

end ATL.Complexity.FlatSAT.Temporal
