import ATL.Encoding.ArrivalCommonRadixMenus

/-! A delimiter below the saved action count keeps the label bits live
during the inline sweep. The proof checks the actual nested instructions.
The hardware sees one top bit per stack, including at the delimiter. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Protect
open Stack Op

def Safe (h : Option Bool) (o : Op) : Prop :=
  o = keep ∨ o = push true ∨ (o = pop ∧ h.isSome = true)

theorem arity (q : Arity.PC) (h : Bank (Option Bool)) :
    Safe h.usedAction (Arity.rule q h).2.usedAction := by
  cases q <;> simp only [Arity.rule] <;> try split
  all_goals exact Or.inl rfl

theorem action (q : Repeat.PC) (h : Bank (Option Bool)) :
    Safe h.usedAction (Repeat.rule q h).2.usedAction := by
  cases q with
  | call j => cases j <;> exact Or.inl rfl
  | rank =>
    simp only [Repeat.rule]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | reset =>
    simp only [Repeat.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | _ =>
    simp only [Repeat.rule]
    try split
    all_goals exact Or.inl rfl

theorem inlineSafe (q : Inline.PC) (h : Bank (Option Bool)) :
    Safe h.usedAction (Inline.rule q h).2.usedAction := by
  cases q with
  | measure b j =>
    cases b <;> cases j <;> first | exact Or.inl rfl | exact arity _ h
  | loop j => cases j <;> first | exact Or.inl rfl | exact action _ h
  | _ =>
    simp only [Inline.rule]
    try split
    all_goals exact Or.inl rfl

theorem safe (q : MenusRun.PC) (h : Bank (Option Bool)) :
    Safe h.usedAction (MenusRun.rule q h).2.usedAction := by
  cases q with
  | call j => cases j <;> first | exact Or.inl rfl | exact inlineSafe _ h
  | _ =>
    simp only [MenusRun.rule]
    try split
    all_goals exact Or.inl rfl

def save (l : Word) (d : Bank Word) : Bank Word :=
  { d with usedAction := d.usedAction ++ false :: l }

def mask (h : Bank (Option Bool)) : Bank (Option Bool) :=
  { h with usedAction := if h.usedAction.getD false then some true else none }

def Unary (d : Bank Word) : Prop := ∃ i, d.usedAction = unary i

theorem view (l : Word) (d : Bank Word) (h : Unary d) :
    mask (top (save l d)) = top d := by
  obtain ⟨i,e⟩ := h
  cases i <;> simp only [mask,save,top,e,unary] <;> rfl

theorem preserve (l : Word) (d : Bank Word) (o : Bank Op) (h : Unary d)
    (ok : Safe (top d).usedAction o.usedAction) :
    applyOps (save l d) o = save l (applyOps d o) ∧ Unary (applyOps d o) := by
  obtain ⟨i,e⟩ := h
  have aux : update o.usedAction (d.usedAction ++ false :: l) =
      update o.usedAction d.usedAction ++ false :: l ∧
      ∃ j, update o.usedAction d.usedAction = unary j := by
    rcases ok with f | f | ⟨f,g⟩
    · rw [f,e]
      exact ⟨rfl,i,rfl⟩
    · rw [f,e]
      exact ⟨rfl,i+1,rfl⟩
    · rw [f,e]
      cases i with
      | zero => simp [top,e,unary] at g
      | succ i => exact ⟨rfl,i,rfl⟩
  refine ⟨?_,aux.2⟩
  simp only [applyOps,save,aux.1]

end ATL.Encoding.Listed.Forward.Common.Restricted.Protect
