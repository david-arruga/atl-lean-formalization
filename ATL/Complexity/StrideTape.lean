import ATL.Complexity.GameStream

/-! Initial advice consists of two row endpoints and a single
distance marker beyond the terminal endpoint. No interior cuts. -/
namespace ATL.Complexity.StrideTape
open FieldDirectory DecisionLink FieldCell

variable (d : FieldDirectory.Row)

def partialTag (p j : Int) : Tag :=
  if j ≤ p ∨ j = finish d then tag d j else .plain

def limit : Int := (finish d : Int)+d.width

def aux (p : Int) (u : Nat) (active : Bool) : Layer := fun j =>
  ⟨partialTag d p j,if j = limit d then some true else none,
    if active ∧ j = p then some false else
      if finish d < j ∧ j ≤ (finish d : Int)+u then some true else none⟩

def state (s : Tape 21) (p : Int) (u : Nat) (active : Bool) := tape (aux d p u active) s

theorem beyond : (finish d : Int) < limit d := by
  have := d.wide
  unfold limit; omega

theorem terminal (p j : Int) : partialTag d p j = .last ↔ j = finish d := by
  by_cases a : j = finish d
  · subst j; simp [partialTag,endTag]
  · have ne : tag d j ≠ .last := by
      unfold tag
      rw [if_neg a]
      split <;> (try split) <;> exact nofun
    simp [partialTag,a]
    split <;> simp [ne]

theorem outside (j : Int) (h : j < d.start ∨ finish d < j) : tag d j = .plain := by
  have b : d.start ≤ finish d := Nat.le_trans (Nat.le_add_right ..) (room d d.count)
  rw [tag,if_neg (by omega),if_neg (by omega),if_neg]
  intro bad
  obtain ⟨n,l,e⟩ := List.any_eq_true.mp bad
  have eq := eq_of_beq e
  have hi : addr d n < finish d := strict d (List.mem_range.mp l)
  have := room d n
  omega

theorem lastTag (j : Int) : partialTag d (finish d) j = tag d j := by
  unfold partialTag
  split
  · rfl
  · exact (outside d _ (by omega)).symm

theorem initial (j : Int) :
    partialTag d d.start j = if j = d.start then .first else
      if j = finish d then .last else .plain := by
  by_cases h : j = d.start
  · subst j; simp [partialTag,(FieldDirectory.first ..).mpr rfl]
  by_cases e : j = finish d
  · simp [partialTag,e,endTag,show (finish d : Int) ≠ d.start by omega]
  rw [partialTag,if_neg h,if_neg e]
  split
  · exact outside d _ (by omega)
  · rfl

theorem advance (p j : Int) (h : j ≠ p+1) :
    partialTag d (p+1) j = partialTag d p j := by
  unfold partialTag
  split <;> split <;> first | rfl | omega

end ATL.Complexity.StrideTape
