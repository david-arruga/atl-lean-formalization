import ATL.Encoding.RelationPolynomial
import ATL.Encoding.RelationSeparation

/-! A lower bound on the actual driver, independent of any event
counter. The two menu streams are reversed by charged physical passes. -/
namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Validation RelationCheck

variable {q p : Nat}

theorem values_ge (xs : List (Fin q)) :
    xs.length ≤ (Gather.values (xs.map Fin.val)).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    simp only [Gather.values,List.map_cons,List.flatMap_cons,Gather.answer,List.length_append,
      List.length_cons] at ih ⊢
    omega

theorem record_ge (xs : Menu (Fin q)) :
    RelationCheck.mass xs ≤ (Rows.record xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have g := values_ge a
    have e : Rows.record (a::xs) = Gather.block (a.map Fin.val) ++ Rows.record xs := by
      simp only [Rows.record,Gather.encoded,List.map_cons,List.flatMap_cons,List.append_assoc]
    rw [e,List.length_append,Gather.block,List.length_cons,List.length_append,
      show RelationCheck.mass (a::xs) = a.length+RelationCheck.mass xs by simp [RelationCheck.mass]]
    omega

theorem volume_ge (X : Table q p) : volume X ≤ (Rows.menus X).length := by
  rw [volume,RelationCheck.sum,Rows.menus,List.length_flatMap]
  exact GameBounds.sum_mono _ _ _ (fun i => record_ge (X.menu i))

theorem lower (K : Nat) (back : Bool) (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    ∃ t, (source (lhs z)).target.game.transitionCount ≤ t ∧
      (machine K back).First (start K back (pair.bits z)) t (finish z) := by
  obtain ⟨i,_,h⟩ := Indexed.first K (pair.bits z)
  have e := (permitted_iff K (pair.bits z) z).mpr ⟨rfl,cap,ok⟩
  rw [Indexed.target,e] at h
  have a : (source (lhs z)).target.game.transitionCount ≤ (x z).length := by
    have g := volume_ge (Initial.left z)
    unfold Initial.left Relation.table at g
    erw [volume_eq] at g
    exact g
  have b : tick (back := back) (.group (Indexed.answer (K := K) z)) =
      forward (Indexed.answer z) := rfl
  have v := resume K back z
  rw [← b] at v
  refine ⟨i+1+remaining back z,?_,h.thenRun (machine K back) State.group groupLink (fun _ => rfl) v⟩
  unfold remaining menusTime turnTime
  omega

theorem separation (C d N : Nat) (back : Bool) :
    ∃ n, ∀ m : Vector Bool (n+1),
      let z := stress n m
      let w := pair.bits z
      N < w.length ∧ legal z ∧ Sets.Reduced (source (lhs z)) ∧ Sets.Reduced (source (rhs z)) ∧
      ∃ t, C*w.length^d < t ∧
        (machine (n+1) back).First (start (n+1) back w) t (finish z) ∧
        result (finish (K := n+1) (back := back) z) = some true := by
  obtain ⟨n,h,g⟩ := scale_witness C d N
  refine ⟨n,?_⟩
  intro m z w
  have len : w.length = 46*n+37 := growth_size n m
  have ok : legal z := ⟨Wire.Growth.valid n,Wire.Growth.valid n⟩
  obtain ⟨t,a,b⟩ := lower (n+1) back z (Nat.le_refl _) ok
  change (Wire.Growth.source n).target.game.transitionCount ≤ t at a
  rw [Wire.Growth.transitions] at a
  refine ⟨by omega,ok,clean_growth n,clean_growth n,t,?_,b,?_⟩
  · rw [len]
    exact Nat.lt_of_lt_of_le g (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a)
  · change Physical.scan (Physical.place [decision z back]) = _
    have e : decision z back = true :=
      (semantic z back ok).mpr ((Relation.yes z back ok).mp (growth_yes n m back))
    rw [Physical.top,e]
    rfl

end ATL.Encoding.Listed.Relation.VM.Pipeline
