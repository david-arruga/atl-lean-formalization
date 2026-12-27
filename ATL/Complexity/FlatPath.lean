import ATL.Complexity.FlatOverlap

/-! One legal path satisfies all selected positive objectives and refutes all selected negative ones. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable {f : Tree k p} {σ : Fin k → Fin n} (M : Model (Fin n) S (Fin p))
theorem respond (h : f.decode.Faithful σ) (e : ¬ f.decode.HasOutsider σ) (s : S) (y : Word) :
    ∃ t, legal M s t ∧ ∀ u ∈ windows f [], maskTag u →
      (sense R σ M s u → elect k y u → target R σ M u t) ∧
      (¬ sense R σ M s u → grand k p (tree f) u ∨ challenge k (tree f) y u →
        ¬ target R σ M u t) := by
  let win := fun u => u ∈ windows f [] ∧ maskTag u ∧ sense R σ M s u ∧ elect k y u
  let block := fun u => u ∈ windows f [] ∧ maskTag u ∧ ¬ sense R σ M s u ∧ challenge k (tree f) y u
  let T := fun u t => target R σ M u t
  have ok (u) (a : win u) : M.Enforces (owner σ u) s (T u) :=
    (strategic R σ M s a.1 a.2.1).mp a.2.2.1
  have bad (u) (a : block u) : ¬ M.Enforces (owner σ u) s (T u) :=
    fun d => a.2.2.1 ((strategic R σ M s a.1 a.2.1).mpr d)
  have cover (u v) (a : win u) (b : block v) (i) (d : owner σ u i) : owner σ v i := by
    obtain ⟨j,l,rfl⟩ := d
    exact ⟨j,b.2.2.2.2 j (by rw [a.2.2.2 j l]; exact low a.1),rfl⟩
  obtain ⟨j,path,r,d⟩ := concur M s (owner σ) T win block ok bad
    (fun _ _ a b _ => shared h a.1 b.1 a.2.1 b.2.1 a.2.2.2 b.2.2.2)
    (fun _ _ a b => unique a.1 b.1 (a.2.2.2.1.symm.trans b.2.2.2.1)) cover
  refine ⟨j,path,fun u a m => ⟨fun l v => r u ⟨a,m,l,v⟩,?_⟩⟩
  rintro l (g|v)
  · exact fun b => l ((strategic R σ M s a m).mpr (replay M s (ownerGrand e g) path b))
  · exact d u ⟨a,m,l,v⟩

end ATL.Complexity.FlatSAT.Temporal
