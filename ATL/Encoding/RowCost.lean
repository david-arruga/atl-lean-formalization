import ATL.Encoding.ScanCost

/-! Field accounting through the last row, including early capacity failure. -/
namespace ATL.Encoding.RowCost
open Block Skip ScanCost

def menus : Nat → Nat → Word → Run Nat
  | 0, b, w => if 0 < b then success 1 w else reject
  | k+1, b, w => step (header w) fun a t =>
    if b < a.val then reject else
      step (menus k (b / a.val) t) fun m => success (m*a.val)

theorem menus_bound (k b : Nat) (w : Word) : Bounded w (menus k b w) := by
  induction k generalizing b w with
  | zero => rw [menus]; split <;> first | exact success_bound .. | exact reject_bound ..
  | succ k ih =>
    rw [menus]
    apply compose (header_bound w)
    intro a t
    split
    · exact reject_bound _
    · exact compose (ih _ _) (fun m r => success_bound (m*a.val) r)

theorem menus_eq (k b : Nat) (w : Word) : (menus k b w).1 = MenuScan.scan k b w := by
  induction k generalizing b w with
  | zero => rw [menus,MenuScan.scan]; split <;> rfl
  | succ k ih =>
    rw [menus,erase,MenuScan.scan]
    simp only [header,attempt]
    cases positive.read w with
    | none => rfl
    | some a =>
      simp only [Option.bind_some,bind]
      split
      · rfl
      · rw [erase,ih]; rfl

def successors (q n : Nat) (w : Word) : Run Unit :=
  if n ≤ w.length / indexWidth q then indices q n w else reject

theorem successors_eq (q n : Nat) (w : Word) :
    (successors q n w).1 = tag (RowScan.successors q n w) := by
  rw [successors,RowScan.successors]
  split
  · exact indices_eq ..
  · rfl

def row (k p q : Nat) (w : Word) : Run Unit :=
  step (attempt (tag (RowScan.mask p w))) fun _ t =>
    step (menus k (t.length / indexWidth q) t) (successors q)

theorem row_bound (k p q : Nat) (hp : 0 < p) (w : Word) :
    Bounded w (row k p q w) := by
  unfold row
  apply compose
  · apply charge
    intro a r h
    obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp hu
    simpa using hp
  · intro _ t
    apply compose (menus_bound ..)
    intro n u
    unfold successors
    split
    · exact indices_bound ..
    · exact reject_bound _

theorem row_eq (k p q : Nat) (w : Word) :
    (row k p q w).1 = tag (RowScan.row k p q w) := by
  simp only [row,erase,attempt,menus_eq,successors_eq,RowScan.row]
  cases RowScan.mask p w with
  | none => rfl
  | some t =>
    change (MenuScan.scan k (t.length / indexWidth q) t).bind _ =
      tag ((MenuScan.scan k (t.length / indexWidth q) t).bind _)
    cases MenuScan.scan k (t.length / indexWidth q) t <;> rfl

def rows (k p q : Nat) : Nat → Word → Run Unit
  | 0, w => success () w
  | n+1, w => step (row k p q w) fun _ => rows k p q n

theorem rows_bound (k p q n : Nat) (hp : 0 < p) (w : Word) :
    Bounded w (rows k p q n w) := by
  induction n generalizing w with
  | zero => exact success_bound ..
  | succ n ih => exact compose (row_bound k p q hp w) (fun _ r => ih r)

theorem rows_eq (k p q n : Nat) (w : Word) :
    (rows k p q n w).1 = tag (many (RowScan.row k p q) n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [rows,erase,many,row_eq]
    simp only [ih]
    cases RowScan.row k p q w <;> rfl

end ATL.Encoding.RowCost
