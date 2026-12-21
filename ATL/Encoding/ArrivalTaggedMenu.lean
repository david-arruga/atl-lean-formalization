import ATL.Encoding.ArrivalTags

/-! Emit proposal fields by copying the selected tags. No identifier
search or index conversion takes place in the inner scan. -/
namespace ATL.Encoding.Listed.Forward.Tags
open Wire.Pull.Header ActionBits
variable {u k : Nat}

def select (a i : Nat) : List Item → List Word × Nat
  | [] => ([],0)
  | (w,t)::ws =>
    let r := select a i ws
    let h := inspect i a w
    (if h.1 then t::r.1 else r.1,h.2+r.2)

def encodeResult (r : List (Fin u) × Nat) := (r.1.map (Field.dest u).bits,r.2)

theorem select_eq (a i : Nat) (fallback : Fin u) (b : Nat) (ws : List Word)
    (bound : b+ws.length ≤ u) :
    select a i (mark u (build b) ws).1 = encodeResult (walk a i fallback b ws) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons] at bound
    have e := ih (b+1) (by omega)
    rw [build] at e
    have h : b < u := by omega
    rw [mark,walk]
    simp only [select,e,encodeResult,dif_pos h,field_eq (⟨b,h⟩ : Fin u)]
    split <;> rfl

def proposed (r : List Word × Nat) := putHeader r.1.length [] ++ r.1.flatten

theorem proposal_eq (r : List (Fin u) × Nat) :
    proposed (encodeResult r) = (Field.dest u).list.bits r.1 := by
  simp only [proposed,encodeResult,List.length_map]
  rfl

def proposals (d : Menus k) (xs : List Item) (a : Fin k) :=
  (List.finRange (d a).val).map fun i => select a.val i.val xs

theorem proposals_eq (d : Menus k) (fallback : Fin u) (b : Nat)
    (ws : List Word) (bound : b+ws.length ≤ u) (a : Fin k) :
    proposals d (mark u (build b) ws).1 a =
      (group d fallback b ws a).map encodeResult := by
  simp only [proposals,group,List.map_map,Function.comp_def,select_eq _ _ fallback b ws bound]

def menu (rs : List (List Word × Nat)) :=
  putHeader rs.length [] ++ rs.flatMap proposed

theorem menu_eq (rs : List (List (Fin u) × Nat)) :
    menu (rs.map encodeResult) = (Field.dest u).list.list.bits (rs.map Prod.fst) := by
  rw [menu,List.length_map,List.flatMap_map]
  change _ = putHeader (rs.map Prod.fst).length [] ++
    (rs.map Prod.fst).flatMap (Field.dest u).list.bits
  simp only [List.length_map,List.flatMap_map,proposal_eq]

end ATL.Encoding.Listed.Forward.Tags
