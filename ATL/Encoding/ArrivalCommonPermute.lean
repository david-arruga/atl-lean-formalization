import ATL.Encoding.ArrivalCommonFirstSlot

/-! Compare two input orders, without charging or assuming a free
reordering algorithm. Each order describes an actual listed row. -/
namespace ATL.Encoding.Listed.Forward.Common.Order
open Scanner
variable {k p u : Nat} (r : Row k p u) (f : Fin k → Fin k)

def permute : Row k p u := ⟨r.labels,fun a => r.moves (f a),fun a => r.positive (f a)⟩

def sequenceOf := (List.finRange k).map f

def Reorders : Prop := (sequenceOf f).Perm (List.finRange k)

theorem seek (as : List (Fin k)) :
    seekCost (permute r f) as = seekCost r (as.map f) := by
  induction as with
  | nil => rfl
  | cons i is ih =>
    rw [seekCost,List.map_cons,seekCost,ih]
    rfl

theorem selected (as : List (Fin k)) :
    commonBits (permute r f) as = commonBits r (as.map f) := by
  have e : (as.map f).find? (fun i => (r.moves i).length == 1) =
      (as.find? (fun i => ((permute r f).moves i).length == 1)).map f := by
    induction as with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons,List.find?_cons,List.find?_cons,ih]
      unfold permute
      cases e : (r.moves (f i)).length == 1 <;> simp
  rw [commonBits,commonBits,e]
  cases as.find? (fun i => ((permute r f).moves i).length == 1) <;> rfl

theorem sum (g : Fin k → Nat) (h : Reorders f) :
    ((List.finRange k).map (fun i => g (f i))).sum = ((List.finRange k).map g).sum := by
  have aux {a b : List Nat} (e : a.Perm b) : a.sum = b.sum := by
    induction e with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ih jh => exact ih.trans jh
  have e := aux (List.Perm.map g h)
  rw [sequenceOf,List.map_map] at e
  exact e

theorem stable (h : Reorders f) :
    (ordinary (permute r f)).length = (ordinary r).length ∧
    (slots (permute r f) (List.finRange k)).length = (slots r (List.finRange k)).length ∧
    slotTime (permute r f) = slotTime r := by
  constructor
  · rw [ordinary,ordinary,List.length_append,List.length_append,menus,menus,
      List.length_flatMap,List.length_flatMap]
    exact congrArg (r.labels.toList.length + ·)
      (sum f (fun a => (menu (r.moves a)).length) h)
  constructor
  · rw [slots,slots,List.length_flatMap,List.length_flatMap]
    exact sum f (fun a => (menu ((pack r).slots a)).length) h
  · have e := sum f (fun a => menuCost (indexWidth u) (r.moves a) + 1) h
    simp only [slotTime,slotCost,permute,e]

end ATL.Encoding.Listed.Forward.Common.Order
