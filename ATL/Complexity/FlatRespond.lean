import ATL.Complexity.FlatOwners

/-! Genuine game states supply answers to every word, including malformed voting patterns. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} (M : Model (Fin n) S (Fin p))

theorem respond (h : f.decode.Faithful σ) (e : ¬ f.decode.HasOutsider σ) (s : S) (y : Word) :
    ∃ t, ∀ u ∈ windows f [], modal u →
      (means σ M s u → elect k y u → means σ M t (body k u)) ∧
      (¬ means σ M s u → grand k p (tree f) u ∨ challenge k (tree f) y u →
        ¬ means σ M t (body k u)) := by
  let win := fun u => u ∈ windows f [] ∧ modal u ∧ means σ M s u ∧ elect k y u
  let block := fun u => u ∈ windows f [] ∧ modal u ∧ ¬ means σ M s u ∧ challenge k (tree f) y u
  let T := fun u t => means σ M t (body k u)
  have ok (u) (a : win u) : M.cpre (owner σ u) (T u) s :=
    (strategic M s a.1 a.2.1).mp a.2.2.1
  have bad (u) (a : block u) : ¬ M.cpre (owner σ u) (T u) s :=
    fun d => a.2.2.1 ((strategic M s a.1 a.2.1).mpr d)
  have cover (u v) (a : win u) (b : block v) (i) (d : owner σ u i) : owner σ v i := by
    obtain ⟨j,l,rfl⟩ := d
    exact ⟨j,b.2.2.2.2 j (by rw [a.2.2.2 j l]; exact low a.1),rfl⟩
  obtain ⟨j,r,d⟩ := together M.toGame s (owner σ) T win block ok bad
    (fun _ _ a b _ => shared h a.1 b.1 a.2.1 b.2.1 a.2.2.2 b.2.2.2)
    (fun _ _ a b => unique a.1 b.1 (a.2.2.2.1.symm.trans b.2.2.2.1)) cover
  refine ⟨M.next s j,fun u a m => ⟨fun l v => r u ⟨a,m,l,v⟩,?_⟩⟩
  rintro l (g|v)
  · exact grandFailure M.toGame s (fun b => l ((strategic M s a m).mpr b)) (ownerGrand e g) j
  · exact d u ⟨a,m,l,v⟩

end ATL.Complexity.FlatSAT
