import ATL.Complexity.FlatRenamed

/-! Exact support, arbitrary renaming and both directions for canonical ATL₁ packets. No extra player is allocated. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

theorem rename_pack (σ : Fin k → Fin n) (a : Fin p) (f : Wide k p) :
    rename σ (ATSWide.read (ATSWide.pack a f)) =
      ATSWide.read (ATSWide.pack a (rename σ f)) := by
  induction f <;> simp only [ATSWide.pack,ATSWide.read,ATSWide.marked,ATSWide.bottom,
    rename,Bool.false_eq_true,if_false,if_true, *]

def paperTight (f : Wide k p) :=
  ∃ (n : Nat) (σ : Fin k → Fin n), 0 < n ∧
    (∀ i j, uses f i → uses f j → σ i = σ j → i = j) ∧
    (∀ j, ∃ i, uses f i ∧ σ i = j) ∧
    ∃ (S : Type) (M : Model (Fin n) S (Fin p)) (s : S), ATSWide.meaning M (rename σ f) s

theorem sameSupport {f : Tree k p} {g : Wide k p}
    (names : ∀ i, f.decode.support i ↔ uses g i)
    (sem : ∀ {n} (σ : Fin k → Fin n) {S : Type} (M : Model (Fin n) S (Fin p)),
      eval true σ M f = ATSWide.meaning M (rename σ g)) :
    tight true f ↔ paperTight g := by
  unfold tight paperTight Formula.Faithful Formula.HasOutsider
  simp only [names,sem,not_exists]
  apply exists_congr
  intro n
  apply exists_congr
  intro σ
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  exact ⟨fun h => Classical.byContradiction fun a => h fun i b c => a ⟨i,b,c⟩,
    fun ⟨i,b,c⟩ t => t i b c⟩

theorem decoded (w : Word) :
    language true w ↔ ∃ x, decodeFormula w = some x ∧
      paper (ATSWide.read x.tree) ∧ paperTight (ATSWide.read x.tree) := by
  unfold language
  apply exists_congr
  intro x
  rw [paper_read]
  exact and_congr Iff.rfl (and_congr Iff.rfl (sameSupport (fun i => (uses_read _ i).symm)
    (by intro n σ S M; exact wide σ M _)))

theorem canonical (a : Fin p) (f : Wide k p) :
    language true (encodeFormula ⟨k,p,ATSWide.pack a f⟩) ↔ paper f ∧ paperTight f := by
  rw [onInput]
  dsimp only
  rw [paper_pack]
  apply and_congr Iff.rfl
  apply sameSupport (uses_pack a f)
  intro n σ S M
  rw [wide,rename_pack,ATSWide.pack_sound]

end ATL.Complexity.FlatSAT.Temporal
