import ATL.Complexity.ImplicitChallengePrefix

/-! The one-step challenge enforces both padded history fields and universal rejection of counterexamples. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def ask (u : p+p ≤ l) (f : CNF.Form m) (a : Fin p → Bool) (r : Fin p) :=
  ∃ x : Fin l → Bool, history u a r x ∧ ∀ v, Projection.fixed l x v → ¬CNF.Holds f v

theorem transfer (h : p+p ≤ m) (u : p+p ≤ l) {x : Fin l → Bool} {v : Fin m → Bool}
    (e : Projection.fixed l x v) (a : Fin p → Bool) (r : Fin p) :
    history h a r v ↔ history u a r x := by
  apply forall_congr'
  intro i
  rw [e (flag h i) (by unfold flag; dsimp; omega),e (prior h i) (by unfold prior; dsimp; omega)]
  rfl

theorem strategic (u : p+p ≤ l) (b : l ≤ m) (f : CNF.Form m)
    {T : Node p → Prop} {a : Fin p → Bool} {r : Fin p} (d : Agrees T a r) :
    force (Nat.le_trans u b) l f r T ↔ ask u f a r := by
  rw [locked _ b]
  apply exists_congr
  intro x
  simp only [criterion _ _ d]
  constructor
  · intro g
    exact ⟨(transfer _ u (pins (m:=m) x) a r).mp (g _ (pins x)).1,fun v e => (g v e).2⟩
  · exact fun g v e => ⟨(transfer _ u e a r).mpr g.1,g.2 v e⟩

variable {k : Nat}
def padded (a : Fin p → Bool) (r : Fin p) (z : Fin k → Bool) (i : Fin (p+p+k)) :=
  if e : i.val < p then ATSSequential.present r ⟨i.val,e⟩
  else if t : i.val < p+p then ATSSequential.earlier a r ⟨i.val-p,by omega⟩
  else z ⟨i.val-(p+p),by omega⟩

theorem fields (a : Fin p → Bool) (r : Fin p) (z : Fin k → Bool) :
    history (by omega : p+p ≤ p+p+k) a r (padded a r z) := by
  intro i
  simp [padded,flag,prior,Nat.not_lt.mpr (Nat.le_add_right p i.val)]

def lastBits (k : Nat) (x : Fin (p+p+k) → Bool) :=
  List.ofFn fun i : Fin k => x (Fin.natAdd (p+p) i)

theorem tailEq (a : Fin p → Bool) (r : Fin p) (z : Fin k → Bool) :
    lastBits k (padded a r z) = List.ofFn z := by
  apply congrArg List.ofFn
  funext i
  simp [padded,show ¬p+p+i.val < p by omega,show ¬p+p+i.val < p+p by omega]

theorem splitFields {x : Fin (p+p+k) → Bool} {a : Fin p → Bool} {r : Fin p}
    (e : history (by omega : p+p ≤ p+p+k) a r x) (w y : Word) :
    ATSVerifier.prefixOf w ++ (List.ofFn x ++ y) =
      ATSSequential.input w a r (lastBits k x ++ y) := by
  have t : List.ofFn x = (List.ofFn (ATSSequential.present r) ++
      List.ofFn (ATSSequential.earlier a r)) ++ lastBits k x := by
    rw [List.ofFn_add,List.ofFn_add]
    apply congrArg (· ++ lastBits k x)
    apply congr
    · exact congrArg List.append (congrArg List.ofFn (funext fun i => (e i).1))
    · exact congrArg List.ofFn (funext fun i => (e i).2)
  rw [t,List.append_assoc _ (lastBits k x)]
  rfl

end ATL.Complexity.Implicit.Hard
