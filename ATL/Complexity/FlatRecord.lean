import ATL.Complexity.FlatOperands

/-! One complete row at a sampled state, including the original root truth values. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))
open Classical in
noncomputable def recordAt (s : S) (w : Word) (i : Nat) : Bool :=
  if h : i < p then decide (M.label s ⟨i,h⟩)
  else decide (sense R σ M s (w.drop (w.length-(i-p))))

noncomputable def record (s : S) (w : Word) (N : Nat) :=
  List.ofFn (fun i : Fin N => recordAt R σ M s w i.val)

theorem recorded (s : S) (w : Word) {N i : Nat} (h : i < N) :
    ATSCell.bit (record R σ M s w N) i = recordAt R σ M s w i := by
  simp [ATSCell.bit,record,h]

theorem recordLabel (s : S) (w : Word) {N : Nat} (h : p+w.length < N) (i : Fin p) :
    ATSCell.bit (record R σ M s w N) i.val = true ↔ M.label s i := by
  rw [recorded _ _ _ _ _ (by omega)]
  simp [recordAt,i.isLt]

theorem recordValue (s : S) {f : Tree k p} {N : Nat} (h : p+(tree f).length < N)
    {u : Word} (a : u ∈ windows f []) :
    value p (record R σ M s (tree f) N) u ↔ sense R σ M s u := by
  have t : u.length ≤ (tree f).length := by
    obtain ⟨b,e⟩ := suffixOf a
    simp [tree,e]
  unfold value
  rw [recorded _ _ _ _ _ (by omega)]
  classical
  unfold recordAt tree
  rw [dif_neg (by omega),show p+u.length-p = u.length by omega,suffix_eq a,decide_eq_true_iff]

theorem coherent_record (s : S) {f : Tree k p} {N : Nat} (h : p+(tree f).length < N) :
    coherent k p (tree f) (record R σ M s (tree f) N) := by
  refine (allWindows _ f []).mpr ?_
  intro u a
  obtain ⟨g,r,rfl,d⟩ := inside a
  have eq (b : Tree k p) (t : Word) (e : putTree b t ∈ windows g r) :=
    (recordValue R σ M s h (d e)).trans (sense_eq R σ M s b t)
  cases g with
  | atom i =>
    rw [atomLaw,eq _ _ (atRoot _ _),recordLabel _ _ _ _ _ h]
    rfl
  | neg g =>
    rw [negLaw,eq _ _ (atRoot _ _),eq g r (by simp [windows,atRoot])]
    rfl
  | disj g j =>
    rw [disjLaw,eq _ _ (atRoot _ _),eq g _ (by simp [windows,atRoot]),eq j r (by simp [windows,atRoot])]
    rfl
  | _ => simp [law,tagAt,putTree]

end ATL.Complexity.FlatSAT.Temporal
