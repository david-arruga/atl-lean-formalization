import ATL.Encoding.ArrivalCommonRadixSkip

/-! A whole-row call must retain the directory parameters and preceding
output. In the row control the player stack is always unary. Protect a
second independent payload there, including the empty-stack boundary. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Archive
open Stack Op Protect

variable (h : Bank (Option Bool))

theorem select (q : Select.PC) : Safe h.player (Select.rule q h).2.player := by
  cases q with
  | pre =>
    simp only [Select.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | send j | tag j =>
    cases j <;> simp only [Select.rule] <;> try split
    all_goals exact Or.inl rfl
  | _ =>
    simp only [Select.rule]
    try split
    all_goals exact Or.inl rfl

theorem seek (q : Seek.PC) : Safe h.player (Seek.rule q h).2.player := by
  cases q with
  | call j => cases j <;> first | exact Or.inl rfl | exact select h _
  | clear =>
    simp only [Seek.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | _ =>
    simp only [Seek.rule]
    try split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem labels (q : Labels.PC) : Safe h.player (Labels.rule q h).2.player := by
  cases q with
  | call j => cases j <;> first | exact Or.inl rfl | exact seek h _
  | _ =>
    simp only [Labels.rule]
    try split
    all_goals exact Or.inl rfl

theorem repeatSafe (q : Repeat.PC) : Safe h.player (Repeat.rule q h).2.player := by
  cases q with
  | call j => cases j <;> first | exact Or.inl rfl | exact select h _
  | _ =>
    simp only [Repeat.rule]
    try split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem aritySafe (q : Arity.PC) : Safe h.player (Arity.rule q h).2.player := by
  cases q with
  | restore =>
    simp only [Arity.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | _ =>
    simp only [Arity.rule]
    try split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem inlineStep (q : Inline.PC) : Safe h.player (Inline.rule q h).2.player := by
  cases q with
  | measure b j => cases b <;> cases j <;> first | exact Or.inl rfl | exact aritySafe h _
  | loop j => cases j <;> first | exact Or.inl rfl | exact repeatSafe h _
  | _ =>
    simp only [Inline.rule]
    try split
    all_goals exact Or.inl rfl

theorem menus (q : MenusRun.PC) : Safe h.player (MenusRun.rule q h).2.player := by
  cases q with
  | call j => cases j <;> first | exact Or.inl rfl | exact inlineStep h _
  | restore =>
    simp only [MenusRun.rule]
    split
    · exact Or.inr (Or.inr ⟨rfl,by assumption⟩)
    · exact Or.inl rfl
  | _ =>
    simp only [MenusRun.rule]
    try split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem safe (q : PrefixRun.PC) : Safe h.player (PrefixRun.rule q h).2.player := by
  cases q with
  | sweep j => cases j <;> first | exact Or.inl rfl | exact menus (Protect.mask h) _
  | finish j => cases j <;> first | exact Or.inl rfl | exact labels h _
  | _ =>
    simp only [PrefixRun.rule]
    try split
    all_goals exact Or.inl rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Archive
