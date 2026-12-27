import ATL.Complexity.ATSFlagScan

/-! Framing is unambiguous in front of arbitrary suffixes, even if an
empty list occurs at any nesting depth. No dimension header is needed. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding

def Framed {α : Type} (f : α → Word) : Prop :=
  ∀ x y u v, f x ++ u = f y ++ v → x = y ∧ u = v

theorem pack_prefix {α : Type} {f : α → Word} (h : Framed f) : Framed (pack f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys u v e
    cases ys with
    | nil =>
      change false :: u = false :: v at e
      exact ⟨rfl,(List.cons.inj e).2⟩
    | cons b ys =>
      rw [pack_cons,List.cons_append] at e
      exact Bool.noConfusion (show false = true from (List.cons.inj e).1)
  | cons a xs ih =>
    intro ys u v e
    rw [pack_cons,List.cons_append] at e
    cases ys with
    | nil => exact Bool.noConfusion (show true = false from (List.cons.inj e).1)
    | cons b ys =>
      rw [pack_cons,List.cons_append,List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,g⟩ := h _ _ _ _ (List.cons.inj e).2
      obtain ⟨rfl,rfl⟩ := ih _ _ _ g
      exact ⟨rfl,rfl⟩

theorem flags_prefix : Framed flags :=
  pack_prefix (fun _ _ _ _ e => List.cons.inj e)

theorem menu_prefix : Framed menu := pack_prefix flags_prefix

theorem row_prefix : Framed row := by
  rintro ⟨l,m⟩ ⟨l',m'⟩ u v e
  change (flags l ++ pack menu m) ++ u = (flags l' ++ pack menu m') ++ v at e
  rw [List.append_assoc,List.append_assoc] at e
  obtain ⟨rfl,g⟩ := flags_prefix _ _ _ _ e
  obtain ⟨rfl,rfl⟩ := pack_prefix menu_prefix _ _ _ _ g
  exact ⟨rfl,rfl⟩

theorem bits_prefix : Framed bits := pack_prefix row_prefix

theorem bits_injective {xs ys : List Row} (e : bits xs = bits ys) : xs = ys :=
  (bits_prefix xs ys [] [] (by rw [e])).1

end ATL.Complexity.ATSFlagScan
