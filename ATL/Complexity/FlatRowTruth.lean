import ATL.Complexity.FlatOutcome

/-! Read all propositional operands along an actual path, with the shared root at time zero. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem proposition (M : Model (Fin n) S (Fin p)) (s : S)
    (label : ∀ i : Fin p, ATSCell.bit x i.val = true ↔ M.label s i)
    (g : Tree k p) (t : Word) (flat : Flat.propOnly g.decode) (v : visit (law k p x) g t) :
    value p x (putTree g t) ↔ eval R σ M g s := by
  induction g generalizing t with
  | atom i => exact ((atomLaw ..).mp v).trans (label i)
  | neg g ih =>
    rw [visit] at v
    exact ((negLaw ..).mp v.1).trans (not_congr (ih _ flat v.2))
  | disj g j ih jh =>
    rw [visit] at v
    exact ((disjLaw ..).mp v.1).trans (or_congr (ih _ flat.1 v.2.1) (jh _ flat.2 v.2.2))
  | _ => exact False.elim flat

theorem rowTruth (d : 2 ≤ N) (r : ready R N σ f x Z) (j : Profile n (tree f)) {u : Word}
    (b : operand f u) (i : Nat) :
    readAt p N (Z j) u (clip N i) ↔ sense R σ (chain d n f x Z) (route d j i) u := by
  obtain ⟨_,_,a⟩ := r j
  obtain ⟨g,t,rfl,sub,l⟩ := b
  rw [sense_eq]
  have v := a.2.2.2.2.1 (position d i)
  apply proposition R _ _ _ g t l
  · exact (visit_iff ..).mpr fun _ e => (allWindows _ f []).mp v _ (sub e)
  · intro q
    cases i with
    | zero =>
      rw [show clip N 0 = 0 by rfl,a.2.2.2.1]
      rfl
    | succ i => rfl

theorem maskedTruth (d : 2 ≤ N) (h : f.decode.Faithful σ) (r : ready R N σ f x Z)
    (l : flat R f) {u : Word} (a : u ∈ windows f []) (m : maskTag u) :
    value p x u ↔ sense R σ (chain d n f x Z) none u := by
  rw [strategic R σ _ _ a m]
  apply enforce R d h r a m
  intro j
  rw [inspect,finiteWatch d]
  obtain ⟨g,b⟩ := operands R l a m
  exact respect R m (rowTruth R d r j g) (fun e => rowTruth R d r j (b e))

end ATL.Complexity.FlatSAT.Temporal
