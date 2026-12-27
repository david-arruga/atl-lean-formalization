import ATL.Complexity.FlatChildren

/-! A semantic word is needed only for existence. Its verification uses local equations. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax
variable {n : Nat} {S : Type} (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))

def means (s : S) (u : Word) : Prop :=
  ∃ (f : Tree k p) (r : Word), readTree k p u = some (f,r) ∧ M.Satisfies (f.decode.renamePlayers σ) s

theorem means_eq (s : S) (f : Tree k p) (r : Word) :
    means σ M s (putTree f r) ↔ M.Satisfies (f.decode.renamePlayers σ) s := by
  simp [means,readTree_putTree]

open Classical in
noncomputable def recordAt (s : S) (w : Word) (i : Nat) : Bool :=
  if h : i < p then decide (M.label s ⟨i,h⟩)
  else decide (means σ M s (w.drop (w.length-(i-p))))

noncomputable def record (s : S) (w : Word) (N : Nat) :=
  List.ofFn (fun i : Fin N => recordAt σ M s w i.val)

theorem recorded (s : S) (w : Word) {N i : Nat} (h : i < N) :
    ATSCell.bit (record σ M s w N) i = recordAt σ M s w i := by
  simp [ATSCell.bit,record,h]

theorem recordLabel (s : S) (w : Word) {N : Nat} (h : p+w.length < N) (i : Fin p) :
    ATSCell.bit (record σ M s w N) i.val = true ↔ M.label s i := by
  rw [recorded _ _ _ _ (by omega)]
  simp [recordAt,i.isLt]

theorem recordValue (s : S) {f : Tree k p} {N : Nat} (h : p+(tree f).length < N)
    {u : Word} (a : u ∈ windows f []) :
    value p (record σ M s (tree f) N) u ↔ means σ M s u := by
  have t : u.length ≤ (tree f).length := by
    obtain ⟨b,e⟩ := suffixOf a
    simp [tree,e]
  unfold value
  rw [recorded _ _ _ _ (by omega)]
  classical
  unfold recordAt tree
  rw [dif_neg (by omega),show p+u.length-p = u.length by omega,suffix_eq a,decide_eq_true_iff]

end ATL.Complexity.FlatSAT
