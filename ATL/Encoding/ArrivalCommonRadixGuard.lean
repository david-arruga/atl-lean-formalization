import ATL.Encoding.ArrivalCommonRadixExtract

/-! During dictionary emission the caller's suffix lives under the
width counter. Check the nested multiplication, conversion and emission
instructions before using this otherwise occupied tape. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Join
open Stack Op Protect

variable (h : Bank (Option Bool))

theorem multiply (j : Setup.Job) (q : Product.PC) :
    Safe h.width (Setup.rule (.product j q) h).2.width := by
  cases q <;> cases j <;> simp only [Setup.rule,Product.rule] <;> try split
  all_goals exact Or.inl rfl

theorem convert (f : Bool) (q : Gauge.PC) :
    Safe h.width (Setup.rule (.convert f q) h).2.width := by
  cases q <;> cases f <;> simp only [Setup.rule,Gauge.rule] <;> try split
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem emit (q : Stride.PC) :
    Safe h.width (Setup.rule (.emit q) h).2.width := by
  cases q with
  | reset =>
    simp only [Setup.rule,Stride.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | _ =>
    simp only [Setup.rule,Stride.rule]
    try split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem safe (q : RadixRow.PC) : Safe h.width (RadixRow.rule q h).2.width := by
  cases q with
  | call j =>
    cases j with
    | product a b => exact multiply h a b
    | convert a b => exact convert h a b
    | drain =>
      simp only [RadixRow.rule,Setup.rule]
      split
      · exact Or.inl rfl
      · split <;> exact Or.inl rfl
    | emit r => cases r <;> first | exact Or.inl rfl | exact emit h _
  | _ =>
    simp only [RadixRow.rule]
    try split
    all_goals exact Or.inl rfl

def swap (h : Bank α) :=
  { h with width := h.usedAction, usedAction := h.width }

def saved (u : Word) (d : Bank Word) := swap (Protect.save u (swap d))
def hidden (h : Bank (Option Bool)) := swap (Protect.mask (swap h))
def Unary (d : Bank Word) := Protect.Unary (swap d)

theorem view (u : Word) (d : Bank Word) (h : Unary d) :
    hidden (top (saved u d)) = top d :=
  congrArg swap (Protect.view u (swap d) h)

theorem preserve (u : Word) (d : Bank Word) (o : Bank Op) (h : Unary d)
    (ok : Safe (top d).width o.width) :
    applyOps (saved u d) o = saved u (applyOps d o) ∧ Unary (applyOps d o) := by
  have g := Protect.preserve u (swap d) (swap o) h ok
  exact ⟨congrArg swap g.1,g.2⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Join
