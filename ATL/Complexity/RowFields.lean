import ATL.Complexity.CountReader

/-! Mask and menu readers on the decision tape. The menu reader checks
the directory, leaving the full successor block unconsumed. -/
namespace ATL.Complexity.RowFields
open Encoding Block Skip DecisionSeq TapeReader

variable {k p : Positive} {w r : Word}

def menus (k : Nat) := many (dropValue positive) k

theorem menus_iff (k : Nat) (w r : Word) :
    menus k w = some r ↔ ∃ d : Menus k, w = (positive.seq k).bits d ++ r :=
  Skip.seq (drop_exact positive) k w r

theorem mask_eq (p : Nat) (w : Word) :
    many (CountItem.item false) p w = RowScan.mask p w := by
  induction p generalizing w with
  | zero => simp [many,RowScan.mask]
  | succ p ih =>
    cases w with
    | nil => simp [many,CountItem.item,RowScan.mask]
    | cons b w =>
      change many (CountItem.item false) p w = _
      rw [ih]
      simp [RowScan.mask]

def delay (n : Nat) := 4*(n+2)^2

theorem mask (k p : Positive) (g w : Word) :
    let a := positive.bits k ++ (positive.bits p ++ g)
    Reads (CountControl.machine false) (a ++ w) a.length (RowScan.mask p.val w)
      (delay (a ++ w).length) := by
  have h := CountReader.bounded false k.val p.val g w p.property
  have eq : CountReader.front false k.val p.val g = positive.bits k ++ (positive.bits p ++ g) := by
    simp [CountReader.front,CountControl.lead,positive,WidthEntry.header]
  dsimp only at h
  rw [eq,mask_eq] at h
  exact mono h (CountReader.quadratic _)

theorem directory (k : Positive) (g w : Word) :
    let a := positive.bits k ++ g
    Reads (CountControl.machine true) (a ++ w) a.length (menus k.val w)
      (delay (a ++ w).length) := by
  have h := CountReader.bounded true 0 k.val g w k.property
  have eq : CountReader.front true 0 k.val g = positive.bits k ++ g := by
    simp [CountReader.front,CountControl.lead,positive,WidthEntry.header]
  dsimp only at h
  rw [eq] at h
  exact mono h (CountReader.quadratic _)

def parse (k p : Nat) (w : Word) := (RowScan.mask p w).bind (menus k)
abbrev machine := follow (CountControl.machine false) (CountControl.machine true)

theorem fields_iff (k p : Nat) (w r : Word) :
    parse k p w = some r ↔ ∃ (v : Vector Bool p) (d : Menus k),
      w = v.toList ++ ((positive.seq k).bits d ++ r) := by
  rw [parse,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp h
    obtain ⟨d,rfl⟩ := (menus_iff ..).mp e
    exact ⟨v,d,rfl⟩
  · rintro ⟨v,d,rfl⟩
    exact ⟨_,(RowScan.mask_iff ..).mpr ⟨v,rfl⟩,(menus_iff ..).mpr ⟨d,rfl⟩⟩

theorem reads (k p : Positive) (g w : Word) :
    let a := positive.bits k ++ (positive.bits p ++ g)
    Reads machine (a ++ w) a.length (parse k.val p.val w)
      (8*((a ++ w).length+2)^2) := by
  let a := positive.bits k ++ (positive.bits p ++ g)
  change Reads machine (a ++ w) a.length _ (8*((a ++ w).length+2)^2)
  rw [show 8*((a ++ w).length+2)^2 = delay (a ++ w).length + delay (a ++ w).length by
    unfold delay; omega]
  apply chain (N := CountControl.machine true) (f := menus k.val) (mask k p g w)
  intro r h
  obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp h
  have e : a ++ (v.toList ++ r) =
      (positive.bits k ++ (positive.bits p ++ (g ++ v.toList))) ++ r := by
    simp [a,List.append_assoc]
  rw [e,List.length_append,Nat.add_sub_cancel]
  simpa only [List.length_append] using directory k (positive.bits p ++ (g ++ v.toList)) r

end ATL.Complexity.RowFields
