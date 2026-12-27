import ATL.Complexity.MarkerWriter

/-! Recognize exactly the one-player universal AX and AG source. Even a single set mask bit excludes an otherwise valid tree. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}

theorem nextMem (c : Vector Bool 1) (f : InputFormula 1 p) (r : Word) :
    FlatSAT.member (putTree (.always c f) r) = InputFormula.members c := by
  funext i; exact propext (FlatSAT.payload c _ i)

def localOK (u : Word) :=
  FlatSAT.boolTag u ∨ ((FlatSAT.modal u ∨ tagAt true false false u) ∧ ¬ FlatSAT.member u (0 : Fin 1))

theorem emptyMask (c : Vector Bool 1) :
    (¬InputFormula.members c 0) ↔ c = #v[false] := by
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact Bool.eq_false_iff.mpr h
  · rintro rfl; exact Bool.false_ne_true

theorem clean (f : InputFormula 1 p) (r : Word) :
    FlatSAT.every 1 p (putTree f r) localOK ↔ f = (SerialMaps.candidate f).toInput := by
  rw [FlatSAT.every_eq]
  induction f generalizing r <;>
    simp only [FlatSAT.visit, *] <;> unfold localOK <;>
    (try simp only [FlatSAT.member_eq,nextMem,emptyMask]) <;>
    simp [FlatSAT.boolTag,FlatSAT.modal,tagAt,putTree,
      CTL.Formula.toInput,SerialMaps.candidate] <;> intro _ <;> change _ ↔ _ = #v[false] <;> simp

def validTree (p : Nat) (w : Word) :=
  (∃ t : InputFormula 1 p, w = putTree t []) ∧ FlatSAT.every 1 p w localOK

theorem valid (w : Word) :
    validTree p w ↔ ∃ f : F p, Small f ∧ w = putTree f.toInput [] := by
  constructor
  · rintro ⟨⟨t,rfl⟩,a⟩
    exact ⟨_,SerialMaps.small t,congrArg (fun u => putTree u []) ((clean ..).mp a)⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨⟨_,rfl⟩,(clean ..).mpr (by rw [SerialMaps.recover f h])⟩

end ATL.Complexity.Marker
