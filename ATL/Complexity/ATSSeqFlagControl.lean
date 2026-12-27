import ATL.Complexity.ATSSeqFlagBank

/-! Local triples occupy the prefix in their original order.
The suffix consists of three control triples per history position. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT Access
variable {m n p : Nat}

def controls (slot : Bool → Fin p → Fin m) (r : Fin p) (j : Fin (3*p)) :=
  packet (Link.control slot r ⟨j.val/3,by omega⟩ ⟨j.val%3,by omega⟩)

theorem row_eq (g : ATSClauses.Instance m n) (slot : Bool → Fin p → Fin m) (r : Fin p) :
    rows (Link.join g slot) r =
      table g ++ (List.finRange (3*p)).map (controls slot r) := by
  apply List.ext_getElem
  · simp [rows,table]
  · intro j h k
    by_cases e : j < n
    · rw [List.getElem_append_left (by simp [table,e])]
      simp only [rows,table,List.getElem_map,List.getElem_finRange,Link.join,Link.locate,
        Fin.val_cast,e,Link.fetch]
      rfl
    · rw [List.getElem_append_right (by simp [table]; omega)]
      simp only [rows,table,List.length_map,List.length_finRange,List.getElem_map,
        List.getElem_finRange,Link.join,Link.locate,Fin.val_cast,e,Link.fetch]
      rfl

variable {X : Type} {C : Context X} {M P : X → Nat}
  {slot : (x : X) → Bool → Fin (P x) → Fin (M x)}

theorem controlItem (hm : Num C M) (hp : Num C P)
    (hs : ∀ x b i, (slot x b i).val = (if b then P x+i.val else i.val))
    {r t : (x : X) → Fin (P x)} {k : X → Fin 3}
    (ur : Num C (fun x => (r x).val)) (ut : Num C (fun x => (t x).val))
    (uk : Num C (fun x => (k x).val)) (i : Fin 3) :
    Emit C (fun x => item (Link.control (slot x) (r x) (t x) (k x) i)) := by
  have cmp := lt ut ur
  have one := equal uk (constant C 1)
  have no := gate (fun b _ => !b) one one
  have dst := plus hp ut
  have var := atom_emit ut cmp
  have past := branch (letter C (decide (i.val = 0))) (atom_emit dst one)
    (atom_emit (plus hm ut) no)
  have h := branch (equal uk (constant C 0)) var
    (branch cmp past (atom_emit dst (letter C false)))
  refine Eq.mp (congrArg (Emit C) ?_) h
  funext x
  simp only [Link.control,beq_iff_eq,decide_eq_true_eq]
  split <;> try split <;> try split
  all_goals simp [item,number,hs]
  all_goals rw [show ((k x).val == 1) = decide ((k x).val = 1) by apply Bool.eq_iff_iff.mpr; simp]

end ATL.Complexity.ATSRetained.Family.Level
