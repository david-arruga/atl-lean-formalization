import ATL.Complexity.ATSWideMeaning

/-! Inspect the actual formula of every printed instance. Its U
guard is a negated atom. Hence the same timed writer works under
both binary conventions, including negative inputs. -/
namespace ATL.Complexity.ATSWide
open Encoding ATSSNSAT

theorem common (m p t : Nat) (M : Model (Fin (players m p).length) (Fin t) (Fin 2))
    (n : Nat) : meaning M (read (query m p n)) = M.Satisfies (query m p n).decode := by
  rw [← Model.region_eq_satisfies]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [query,read,marked,Bool.false_eq_true,if_false,meaning,ih,
      InputFormula.decode,Model.region]
    exact funext fun i => propext (M.reachUntil_iff_layer _ _ _ i)

theorem same {m n p : Nat} (x : Instance m n p) (h : 0 < p) :
    Holds (reduction x h) ↔ ATSOnWords.Holds (reduction x h) := by
  unfold Holds ATSOnWords.Holds reduction word
  simp only [Listed.Wire.roundTrip,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,u,g⟩
    exact ⟨_,rfl,u,Eq.mp (congrFun (common m p _ _ p) _) g⟩
  · rintro ⟨_,rfl,u,g⟩
    exact ⟨_,rfl,u,Eq.mpr (congrFun (common m p _ _ p) _) g⟩

theorem hardness {L : Language} (h : InDelta2P L) : HardWriter.Reduces L Holds := by
  obtain ⟨V,s,k,⟨d,n,a,M,dec⟩,ok⟩ := h.sequential
  refine ⟨_,(ATSRetained.SequentialStream.writer (ATSRetained.SequentialFlags.stream ATSRetained.sequentialFlags)) M s k d,fun w => ?_⟩
  obtain ⟨_,g,_⟩ := ATSSequential.project M dec s k w
  refine Iff.trans ?_ (g.trans (ok w).symm)
  rw [ATSSequential.write_eq]
  dsimp only [ATSClauses.Emit.extra]
  rw [ATSSequential.build_eq]
  exact same _ _

end ATL.Complexity.ATSWide
