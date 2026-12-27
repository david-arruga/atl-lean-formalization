import ATL.Complexity.FlatPreserve

/-! Tight satisfiability in an arbitrary game gives a root certificate and a bounded response to every universal word. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

def tight (f : Tree k p) :=
  ∃ (n : Nat) (σ : Fin k → Fin n), 0 < n ∧ f.decode.Faithful σ ∧ ¬ f.decode.HasOutsider σ ∧
    ∃ (S : Type) (M : Model (Fin n) S (Fin p)) (s : S), eval R σ M f s

theorem forward {f : Tree k p} (l : flat R f) (room : p+(tree f).length < N)
    (len : (windows f []).length+2 ≤ N) (h : tight R f) : condition R k p (tree f) N := by
  obtain ⟨n,σ,pos,d,e,S,M,s,truth⟩ := h
  have name : ∃ i, named k p (tree f) i := by
    apply Classical.byContradiction
    exact fun a => e ⟨⟨0,pos⟩,fun i b _ => a ⟨i,(named_eq ..).mpr b⟩⟩
  have t := (recordValue R σ M s room (atRoot f [])).mpr ((sense_eq R σ M s f []).mpr truth)
  refine ⟨record R σ M s (tree f) N,by simp [record],fun y _ => ?_⟩
  obtain ⟨v,u,a⟩ := respond R M d e s y
  obtain ⟨z,b,q,c,j⟩ := preserve R σ M l room len v
  rw [u.1] at q
  refine ⟨z,b,(flat_iff R f []).mpr l,name,t,q,c,(allWindows _ f []).mpr ?_⟩
  intro w g m
  rw [recordValue R σ M s room g,j w g m]
  exact a w g m

theorem tight_original (f : Tree k p) : tight false f ↔ f.decode.TightSatisfiable := by
  constructor
  · rintro ⟨n,σ,pos,h,e,S,M,s,t⟩
    rw [original] at t
    exact ⟨n,σ,h,e,finiteSatisfiable_of_satisfies pos f.decode.baseAtom M t⟩
  · rintro ⟨n,σ,h,e,_,A,s,t⟩
    exact ⟨n,σ,A.players_pos,h,e,_,A.toModel,s,by rwa [original]⟩

end ATL.Complexity.FlatSAT.Temporal
