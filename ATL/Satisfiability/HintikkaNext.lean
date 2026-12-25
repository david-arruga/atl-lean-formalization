import ATL.Satisfiability.HintikkaOrder
import ATL.Completeness.MoveTable

/-! GS09 (Next), step 2. A profile determines a set of formulas, so
reusing an equal prestate requires no choice of a new identifier. -/
namespace ATL.Hintikka.Tableau.Order
open Form
variable {n : Nat} {P : Type} {D : SetOf (Fin n) P} (o : Order D)

abbrev owner (i : o.Low) := (o.pos.get i).1
abbrev goal (i : o.Low) := (o.pos.get i).2
abbrev challenged (q : o.High) := (o.negs.get q).1
abbrev target (q : o.High) := (o.negs.get q).2

def fires (v : o.Profile) (i : o.Low) :=
  ∀ a, o.owner i a → (v a).val = i.val

/-- The residue is only consulted at a negative index. With no proper
negative formula there are no such indices. -/
def selects (v : o.Profile) (q : o.High) :=
  MoveTable.vote o.pos.length o.negs.length v % o.negs.length = q.val ∧
  ∀ a, ¬ o.challenged q a → o.pos.length ≤ (v a).val

def bodies (v : o.Profile) : SetOf (Fin n) P := fun f =>
  (∃ i, o.fires v i ∧ f = o.goal i) ∨ (∃ q, o.selects v q ∧ f = neg (o.target q))

def prestate (p : P) (v : o.Profile) : SetOf (Fin n) P := fun f =>
  o.bodies v f ∨ ((¬ ∃ g, o.bodies v g) ∧ f = top p)

theorem low_mem (i : o.Low) : D (next (o.owner i) (o.goal i)) :=
  (o.positive _).mp (List.get_mem o.pos i)

theorem high_mem (q : o.High) :
    D (neg (next (o.challenged q) (o.target q))) ∧ ∃ a, ¬ o.challenged q a :=
  (o.negative _).mp (List.get_mem o.negs q)

variable {o} {v : o.Profile} {i j : o.Low} {q r : o.High}

theorem unique_owner (h : o.fires v i) (k : o.fires v j) {a}
    (b : o.owner i a) (d : o.owner j a) : i = j :=
  Fin.ext ((h a b).symm.trans (k a d))

theorem unique_selected (h : o.selects v q) (k : o.selects v r) : q = r :=
  Fin.ext (h.1.symm.trans k.1)

theorem contained (h : o.fires v i) (k : o.selects v q) {a}
    (b : o.owner i a) : o.challenged q a := by
  apply Classical.byContradiction
  intro d
  exact Nat.not_le_of_lt i.isLt ((h a b) ▸ k.2 a d)

variable (o)

theorem force (i : o.Low) (p : P) :
    ∃ move : Fin n → Fin o.width, ∀ v : o.Profile,
      (∀ a, o.owner i a → v a = move a) → o.prestate p v (o.goal i) := by
  refine ⟨fun _ => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩,fun v h =>
    .inl (.inl ⟨i,fun a b => congrArg Fin.val (h a b),rfl⟩)⟩

theorem respond (q : o.High) (p : P) (move : (a : Fin n) → o.challenged q a → Fin o.width) :
    ∃ v : o.Profile, (∀ a (h : o.challenged q a), v a = move a h) ∧
      o.prestate p v (neg (o.target q)) := by
  obtain ⟨v,e,h,k⟩ := MoveTable.reply (m := o.pos.length) (Nat.le_refl _) _
    (o.high_mem q).2 q move
  exact ⟨v,e,.inl (.inr ⟨q,⟨k,fun a b => (h a b).1⟩,rfl⟩)⟩

theorem pre_bound {F : SetOf (Fin n) P} (en : Enough F) (incl : Sub D F)
    {p : P} (ser : F (serial p)) (v : o.Profile) : Sub (o.prestate p v) F := by
  rintro f ((⟨i,_,rfl⟩|⟨q,_,rfl⟩)|⟨_,rfl⟩)
  · exact en _ (incl _ (o.low_mem i)) _ (by simp [needs])
  · exact en _ (incl _ (o.high_mem q).1) _ (by simp [needs,Hintikka.negative])
  · exact en _ ser _ (by simp [serial,needs])

end ATL.Hintikka.Tableau.Order
