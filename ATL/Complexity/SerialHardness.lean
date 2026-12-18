import ATL.Complexity.HardFullWriter

/-! Finite serial CTL with just Boolean syntax, AX and AG. The word
format shares tags with the one-player translation. A universal
modality uses the false mask bit. Only fragment words can belong. -/
namespace ATL.Complexity.SerialHardness
open Encoding HardLogic HardFragment HardWriter HardReduction

def code {p : Nat} (f : F p) := encodeFormula ⟨1,p,f.toInput⟩

def language : Language := fun w =>
  ∃ p, ∃ f : F p, Small f ∧ w = code f ∧ CTL.FiniteSatisfiable f

theorem included {w : Word} (h : language w) : SATInput.language w := by
  obtain ⟨p,f,_,eq,sat⟩ := h
  exact ⟨⟨1,p,f.toInput⟩,eq,(CTL.Formula.finiteSatisfiable_toInput f).mpr sat⟩

theorem canonical {p : Nat} (f : F p) (small : Small f) :
    language (code f) ↔ CTL.FiniteSatisfiable f := by
  constructor
  · intro h
    obtain ⟨y,eq,hy⟩ := included h
    have e := (decodeFormula_iff _ _).mpr eq
    rw [(decodeFormula_iff _ _).mpr
      (show code f = encodeFormula ⟨1,p,f.toInput⟩ from rfl)] at e
    cases Option.some.inj e
    exact (CTL.Formula.finiteSatisfiable_toInput f).mp hy
  · exact fun h => ⟨p,f,small,rfl,h⟩

theorem target_iff {n a : Nat} (M : Machine n a) (k : Nat) (w : Word) :
    language (target M k w) ↔ CTL.FiniteSatisfiable (encode M w ((w.length+2)^k)) :=
  canonical _ (fragment M _ _ w)

theorem reduction {L : Language} (h : InEXPTIME L) :
    LogSpaceReduces L language := by
  obtain ⟨k,n,a,M,hm⟩ := semantic h
  exact ⟨target M k,HardFullWriter.writer M k,
    fun w => (target_iff M k w).trans (hm w)⟩

theorem hard : Hard language := by
  intro L h
  obtain ⟨f,writer,correct⟩ := reduction h
  exact ⟨f,ofSpace writer,correct⟩

end ATL.Complexity.SerialHardness
