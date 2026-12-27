import ATL.Complexity.ImplicitClass
import ATL.Complexity.ATSCellWitness

/-! The two blocks can each be fixed to the raw input length
plus two. The menu headers in the designated row pay for both
independent encodings. Padding does not change a legal action. -/
namespace ATL.Complexity.Implicit
open Encoding Guarded Listed.Certificate
variable {k p q : Nat}

theorem menu_size (d : Menus k) :
    Listed.choices d ≤ ((Listed.Field.positive.directory k).bits d).length := by
  change Listed.choices d ≤ ((List.finRange k).flatMap (fun i => putHeader (d i).val [])).length
  unfold Listed.choices
  induction List.finRange k with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,putHeader_length]
    omega

theorem row_size (r : Guarded.Row k p q) (hp : 0 < p) :
    Listed.choices r.menus ≤ ((Wire.row k p q hp).bits r).length := by
  change _ ≤ (r.labels.toList ++ ((Listed.Field.positive.directory k).bits r.menus ++
    (Wire.program k q).bits r.program)).length
  have := menu_size r.menus
  rw [List.length_append,List.length_append]
  omega

theorem fits (x : Wire.Query) :
    Listed.choices (x.rows x.start).menus ≤ (Wire.encode x).length+2 := by
  let f := fun t => (Wire.row x.players.val x.atoms.val x.states.val x.atoms.property).bits (x.rows t)
  have h : (f x.start).length ≤ ((List.finRange x.states.val).flatMap f).length := by
    obtain ⟨l,r,a⟩ := List.append_of_mem (List.mem_finRange x.start)
    rw [a,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
    omega
  have e : Listed.choices (x.rows x.start).menus ≤ (f x.start).length :=
    row_size _ x.atoms.property
  unfold Wire.encode Wire.frame
  simp only [List.length_append]
  change _ ≤ _ + (_ + (_ + (_ + ((List.finRange x.states.val).flatMap f).length))) + _ + 2
  omega

theorem padded {d : Menus k} (j : Joint d) {n : Nat} (h : Listed.choices d ≤ n) :
    ∃ z : Word, z.length = n ∧ profile d z = j := by
  have l := Nat.le_trans (short j) h
  let t := List.replicate (n-(witness j).length) false
  refine ⟨witness j ++ t,by simp [t]; omega,?_⟩
  funext i
  have e := ATSCell.extendBits (pack (values j)) ⟨i.val,by simp [pack]⟩ t
  have u : ATSPromise.Guess.value (witness j ++ t) i.val = (j i).val := by
    change _ = values j i
    simpa [witness,pack,List.getElem_finRange] using e
  simp [profile,action,u]

end ATL.Complexity.Implicit
