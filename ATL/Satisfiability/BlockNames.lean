import ATL.Satisfiability.BlockSize
import ATL.Satisfiability.TreeAlphabet

/-! The semantic form for an arbitrary ambient vocabulary numbers
only occurring propositions. It uses no extra player, even on a
formula whose coalition annotations have empty support. -/
namespace ATL.Block
variable {A Atom : Type} {k p : Nat}

theorem xs_support (C : A → Prop) (f : One A) (d : Nat) (a : A) :
    (xs C f (d+1)).support a ↔ C a ∨ f.support a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [xs,Formula.support,ih,or_self_left]

theorem quiet (d : Nat) (a : A) : ¬ (schedule d).support a := by
  induction d <;>
    simp [schedule,Formula.conj,Formula.support,mark,bit,empty, *]

theorem support (f : Formula A (Fin p)) (a : A) :
    (translate f).support a ↔ f.support a := by
  have sub (v : Formula A (Fin p)) : (code v).support a ↔ v.support a := by
    induction v <;>
      simp only [code,Formula.support,Formula.conj,Formula.imp,slot,width,xs_support, *] <;>
      simp [mark,bit,Formula.conj,Formula.support,empty, *]
  simp [translate,frame,law,Formula.conj,Formula.imp,Formula.support,
    sub,quiet,mark,bit,empty]

open Model.Moore TreeAutomaton

theorem finite (pos : 0 < k) (f : Formula (Fin k) (Fin p)) :
    ConcurrentSat pos f ↔ FiniteSatisfiable f := by
  constructor
  · rintro ⟨_,F,V,s,h⟩
    exact finiteSatisfiable_of_satisfies pos f.baseAtom (F.model V) h
  · rintro ⟨q,M,s,h⟩
    exact ⟨Fin q,⟨M.moveCount,M.moves_pos,M.transition⟩,M.label,s,h⟩

noncomputable def named (f : Formula (Fin k) Atom) := translate (numbered f)

theorem named_iff (pos : 0 < k) (f : Formula (Fin k) Atom) :
    ConcurrentSat pos (named f) ↔ ConcurrentSat pos f := by
  rw [named,finite,equivalent,← finite pos,numbered_sat]

theorem named_size (f : Formula (Fin k) Atom) :
    (named f).nodeCount ≤ (2*f.nodeCount+21)*f.nodeCount + 26*f.nodeCount + 59 := by
  have h := size (numbered f)
  rw [numbered,number_length] at h
  have a := (names_spec f).2
  exact Nat.le_trans h (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) _)

theorem named_support (f : Formula (Fin k) Atom) (a : Fin k) :
    (named f).support a ↔ f.support a := by
  rw [named,support,numbered]
  have aux {r : Nat} (i : Atom → Fin r) (g : Formula (Fin k) Atom) :
      (number i g).support a ↔ g.support a := by
    induction g <;> simp_all [number,Formula.support]
  exact aux _ _

end ATL.Block
