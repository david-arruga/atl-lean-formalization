import ATL.Complexity.FlatRespond

/-! Completeness of the bounded response test. Use one fixed root record for all challenge strings. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} (M : Model (Fin n) S (Fin p))

def condition (k p : Nat) (w : Word) (N : Nat) :=
  ∃ x : Word, x.length = N ∧ ∀ y : Word, y.length = N^3 →
    ∃ z : Word, z.length = N ∧ accept k p w x y z

theorem forward (h : f.decode.Faithful σ) (e : ¬ f.decode.HasOutsider σ) (pos : 0 < n)
    (s : S) (truth : M.Satisfies (f.decode.renamePlayers σ) s)
    (flat : Flat.nextOnly f.decode) {N : Nat} (room : p+(tree f).length < N) :
    condition k p (tree f) N := by
  have name : ∃ i, named k p (tree f) i := by
    apply Classical.byContradiction
    exact fun d => e ⟨⟨0,pos⟩,fun i a _ => d ⟨i,(named_eq ..).mpr a⟩⟩
  have start := (recordValue σ M s room (atRoot f [])).mpr ((means_eq σ M s f []).mpr truth)
  refine ⟨record σ M s (tree f) N,by simp [record],fun y _ => ?_⟩
  obtain ⟨t,a⟩ := respond M h e s y
  refine ⟨record σ M t (tree f) N,by simp [record],(checked_eq ..).mpr flat,name,start,
    coherent_record σ M s room,coherent_record σ M t room,(allWindows _ f []).mpr ?_⟩
  intro u b m
  have c : body k u ∈ windows f [] := by
    obtain ⟨c,g,r,rfl,d⟩ := nextWindow b m
    rw [body_eq]; exact d (atRoot ..)
  rw [recordValue σ M s room b,recordValue σ M t room c]
  exact a u b m

end ATL.Complexity.FlatSAT
