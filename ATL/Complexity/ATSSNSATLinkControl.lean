import ATL.Complexity.ATSSNSATAnswers
import ATL.Complexity.ATSClauseCNFWriter

/-! Three extra clauses per history position. Clause zero stores
whether the slot precedes the current question. Clauses one and two
copy an available answer in both directions. An unavailable answer
is explicitly set to false, without any reference to that level. -/
namespace ATL.Complexity.ATSSNSAT.Link
variable {m p : Nat} (slot : Bool → Fin p → Fin m) (r t : Fin p)

abbrev Triple (m p : Nat) := Fin 3 → Var m p × Bool

def hits (v : Var m p → Bool) (a : Triple m p) : Prop :=
  ∃ i, v (a i).1 = (a i).2

def control (k : Fin 3) : Triple m p := fun i =>
  if k.val = 0 then (.inl (slot false t),decide (t.val < r.val))
  else if t.val < r.val then
    if i.val = 0 then (.inl (slot true t),decide (k.val = 1))
    else (.inr t,decide (k.val ≠ 1))
  else (.inl (slot true t),false)

theorem control_earlier (k i : Fin 3) (u : Fin p)
    (h : (control slot r t k i).1 = .inr u) : u.val < r.val := by
  unfold control at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · cases h; assumption
    · contradiction

def pins (v : Fin m → Bool) (z : Fin p → Bool) :=
  v (slot false t) = decide (t.val < r.val) ∧
  v (slot true t) = (if t.val < r.val then z t else false)

theorem hit_pair (v : Var m p → Bool) (a b : Var m p × Bool) :
    hits v (fun i => if i.val = 0 then a else b) ↔
      v a.1 = a.2 ∨ v b.1 = b.2 := by
  constructor
  · rintro ⟨i,h⟩
    dsimp only at h
    split at h
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem hit_unit (v : Var m p → Bool) (a : Var m p × Bool) :
    hits v (fun _ => a) ↔ v a.1 = a.2 :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

theorem all_three (P : Fin 3 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
  rintro ⟨a,b,c⟩ i
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;> assumption

theorem control_iff (v : Fin m → Bool) (z : Fin p → Bool) :
    (∀ k, hits (Sum.elim v z) (control slot r t k)) ↔ pins slot r t v z := by
  rw [all_three]
  unfold control
  by_cases h : t.val < r.val
  · simp only [h,if_true,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Nat) ≠ 0 from by decide,show (2 : Nat) ≠ 0 from by decide,if_false,
      hit_pair,hit_unit,Sum.elim_inl,Sum.elim_inr,pins]
    cases v (slot true t) <;> cases z t <;> simp
  · simp [h,hit_unit,pins]

end ATL.Complexity.ATSSNSAT.Link
