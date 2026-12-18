import ATL.Complexity.ValidTag

/-! Reject noncanonical words on both sides of the negation transform. -/
namespace ATL.Complexity.ValidSyntax
open Encoding ValidTag

def language (r : Nat) : Language := fun w => fixedValid r w = true
def unsat : Language := fun w =>
  ∃ x, w = encodeFormula x ∧ 0 < x.players ∧ ¬ FiniteSatisfiable x.tree.decode

theorem headers {r p : Nat} {w : Word} {x : FormulaInput}
    (h : field r p w = encodeFormula x) : x.players = r ∧ x.atoms = p := by
  have t := congrArg readHeader h
  simp only [field,encodeFormula,putFormula,readHeader_putHeader,Option.some.injEq,Prod.mk.injEq] at t
  have q := congrArg readHeader t.2
  rw [readHeader_putHeader,readHeader_putHeader] at q
  exact ⟨t.1.symm,(Prod.mk.inj (Option.some.inj q)).1.symm⟩

theorem remove {r p : Nat} {w : Word} {x : FormulaInput}
    (h : field r p (HardDeadline.negBits ++ w) = encodeFormula x) :
    ∃ y, field r p w = encodeFormula y ∧ x = y.neg := by
  obtain ⟨rfl,rfl⟩ := headers h
  rcases x with ⟨k,n,f⟩
  have strip {m : Nat} {u v : Word} (e : putHeader m u = putHeader m v) : u = v := by
    have q := congrArg readHeader e
    rw [readHeader_putHeader,readHeader_putHeader] at q
    exact (Prod.mk.inj (Option.some.inj q)).2
  have e : false :: false :: true :: w = putTree f [] := strip (strip h)
  cases f <;> simp only [putTree,List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,
    and_self,true_and,false_and] at e
  all_goals first | contradiction | exact ⟨⟨k,n,_⟩,congrArg (field k n) e,rfl⟩

theorem transfer (r p : Nat) (w : Word) :
    unsat (field r p (HardDeadline.negBits ++ w)) ↔ language r (field r p w) := by
  rw [language,fixedValid_iff]
  constructor
  · rintro ⟨x,h,pos,no⟩
    obtain ⟨y,e,rfl⟩ := remove h
    have k := (headers e).1
    exact ⟨y,e,k ▸ (show 0 < y.players from pos),k,(finiteValid_iff_neg_unsat y).mpr no⟩
  · rintro ⟨x,e,pos,k,h⟩
    obtain ⟨rfl,rfl⟩ := headers e
    have t : w = putTree x.tree [] := by
      have q := congrArg readHeader e
      simp only [field,encodeFormula,putFormula,readHeader_putHeader,Option.some.injEq,Prod.mk.injEq] at q
      have u := congrArg readHeader q.2
      rw [readHeader_putHeader,readHeader_putHeader] at u
      exact (Prod.mk.inj (Option.some.inj u)).2
    exact ⟨x.neg,by rw [t]; rfl,pos,(finiteValid_iff_neg_unsat x).mp h⟩

end ATL.Complexity.ValidSyntax
