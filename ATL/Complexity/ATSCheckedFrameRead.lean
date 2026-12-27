import ATL.Complexity.ATSCheckedFrame

/-! Complete physical frame recognition on all binary words. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family
variable {X : Type} {C : Context X} {w : X → Word}

theorem dimension (h : Emit C w) :
    Bit C (fun x => good (w x)) ∧ Num C (fun x => (dim (w x)).val) ∧
    Emit C (fun x => Count.rest (w x)) := by
  obtain ⟨_,b,n,t⟩ := Count.read h
  refine ⟨b,?_,t⟩
  have a := branch (lt (constant C 0) n) n (constant C 1)
  have e (w : Word) : ATSPrintIndex.unary (dim w).val =
      (if decide (0 < Count.amount w) then ATSPrintIndex.unary (Count.amount w)
        else ATSPrintIndex.unary 1) := by
    by_cases g : 0 < Count.amount w <;> simp [dim,g]
  simpa only [Num,e] using a

theorem checkedFrame (h : Emit C w) :
    Bit C (fun x => (Wire.frame.run (w x)).1.isSome) ∧
    Num C (fun x => (players (w x)).val) ∧ Num C (fun x => (atoms (w x)).val) ∧
    Num C (fun x => (states (w x)).val) ∧ Emit C (fun x => tailBits (w x)) := by
  obtain ⟨k,a,t⟩ := dimension h
  obtain ⟨p,b,u⟩ := dimension t
  obtain ⟨q,c,v⟩ := dimension u
  obtain ⟨s,_,d⟩ := Destination.read c (fun x => (states (w x)).property) v
  obtain ⟨r,f⟩ := checkedRows a b c (fun x => (atoms (w x)).property)
    (fun x => (states (w x)).property) d
  refine ⟨?_,a,b,c,f⟩
  apply Test.toBit
  simp only [frameIff,passed]
  exact (Test.bit k).both ((Test.bit p).both ((Test.bit q).both ((Test.bit s).both r)))

end ATL.Complexity.ATSPromise.Checked
