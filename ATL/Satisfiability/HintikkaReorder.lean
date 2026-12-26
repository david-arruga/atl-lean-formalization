import ATL.Satisfiability.HintikkaSweep

/-! Changing the Next order. A permutation of individual high digits
need not commute with the sum modulo the number of proper negatives.
Preserve the low voters and the high electorate, then solve for the
new collective residue. Only the resulting profile is transported. -/
namespace ATL.Hintikka.Tableau.Order
open Form
variable {n : Nat} {P : Type} {D : Label n P} (o r : Order D)

theorem index_unique {X : Type} (l : List X) (nd : l.Nodup)
    (a b : Fin l.length) (eq : l.get a = l.get b) : a = b := by
  induction l with
  | nil => exact Fin.elim0 a
  | cons x t ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rename_i j
      change x = t.get j at eq
      exact (p (eq.symm ▸ (List.get_mem t j))).elim
    · rename_i j
      change t.get j = x at eq
      exact (p (eq ▸ (List.get_mem t j))).elim
    · exact congrArg Fin.succ (ih q _ _ eq)

theorem low_match (i : o.Low) : ∃ j : r.Low, o.pos.get i = r.pos.get j := by
  obtain ⟨j,e⟩ := List.mem_iff_get.mp ((r.positive _).mpr (o.low_mem i))
  exact ⟨j,e.symm⟩

theorem high_match (i : o.High) : ∃ j : r.High, o.negs.get i = r.negs.get j := by
  obtain ⟨j,e⟩ := List.mem_iff_get.mp ((r.negative _).mpr (o.high_mem i))
  exact ⟨j,e.symm⟩

structure Same (v : o.Profile) (w : r.Profile) : Prop where
  low : ∀ i j, o.pos.get i = r.pos.get j → (o.fires v i ↔ r.fires w j)
  high : ∀ i j, o.negs.get i = r.negs.get j → (o.selects v i ↔ r.selects w j)

theorem remap (v : o.Profile) : ∃ w, o.Same r v w := by
  let L (a : Fin n) := (v a).val < o.pos.length
  let m (a : Fin n) (h : L a) : Fin r.width :=
    ⟨(o.low_match r ⟨(v a).val,h⟩).choose.val,
      Nat.lt_of_lt_of_le (o.low_match r ⟨(v a).val,h⟩).choose.isLt (Nat.le_add_right ..)⟩
  have preserve (w : r.Profile) (k : ∀ a h, w a = m a h)
      (z : ∀ a, ¬ L a → r.pos.length ≤ (w a).val) :
      (∀ a, o.pos.length ≤ (v a).val ↔ r.pos.length ≤ (w a).val) ∧
      ∀ i j, o.pos.get i = r.pos.get j → (o.fires v i ↔ r.fires w j) := by
    constructor
    · intro a
      by_cases h : L a
      · rw [k a h]
        exact iff_of_false (Nat.not_le_of_lt h)
          (Nat.not_le_of_lt (o.low_match r ⟨(v a).val,h⟩).choose.isLt)
      · exact iff_of_true (Nat.le_of_not_gt h) (z a h)
    intro i j e
    have digit (a : Fin n) : (v a).val = i.val ↔ (w a).val = j.val := by
      by_cases h : L a
      · let u : o.Low := ⟨(v a).val,h⟩
        let t := (o.low_match r u).choose
        have b : o.pos.get u = r.pos.get t := (o.low_match r u).choose_spec
        rw [k a h]
        change u.val = i.val ↔ t.val = j.val
        constructor
        · intro d
          have eq : u = i := Fin.ext d
          exact congrArg Fin.val (index_unique _ r.posDistinct t j
            (b.symm.trans ((congrArg o.pos.get eq).trans e)))
        · intro d
          have eq : t = j := Fin.ext d
          exact congrArg Fin.val (index_unique _ o.posDistinct u i
            (b.trans ((congrArg r.pos.get eq).trans e.symm)))
      · have x := z a h
        have y := Nat.le_of_not_gt h
        have := i.isLt
        have := j.isLt
        omega
    unfold fires owner
    rw [e]
    exact forall_congr' fun a => imp_congr_right fun _ => digit a
  by_cases out : ∃ a, ¬ L a
  · have pos : 0 < o.negs.length := by
      obtain ⟨a,h⟩ := out
      have := (v a).isLt
      unfold width at this
      unfold L at h
      omega
    let i : o.High := ⟨MoveTable.vote o.pos.length o.negs.length v % o.negs.length,
      Nat.mod_lt _ pos⟩
    obtain ⟨j,b⟩ := o.high_match r i
    obtain ⟨w,k,z,d⟩ := MoveTable.reply (m := r.pos.length) (Nat.le_refl _) L out j m
    obtain ⟨a,l⟩ := preserve w k (fun x h => (z x h).1)
    refine ⟨w,l,fun u t eq => ?_⟩
    unfold selects challenged
    rw [d,eq]
    apply and_congr
    · change i.val = u.val ↔ j.val = t.val
      constructor
      · intro p
        exact congrArg Fin.val (index_unique _ r.negDistinct j t
          (b.symm.trans ((congrArg o.negs.get (Fin.ext p)).trans eq)))
      · intro p
        exact congrArg Fin.val (index_unique _ o.negDistinct i u
          (b.trans ((congrArg r.negs.get (Fin.ext p)).trans eq.symm)))
    · exact forall_congr' fun x => imp_congr_right fun _ => a x
  · have each (a : Fin n) : L a := Classical.byContradiction fun h => out ⟨a,h⟩
    let w := fun a => m a (each a)
    obtain ⟨a,l⟩ := preserve w (fun _ _ => rfl) (fun x h => (h (each x)).elim)
    refine ⟨w,l,fun i j e => ?_⟩
    obtain ⟨x,h⟩ := (o.high_mem i).2
    have b : ¬ r.challenged j x := by unfold challenged at *; rw [← e]; exact h
    exact iff_of_false (fun u => Nat.not_le_of_lt (each x) (u.2 x h))
      (fun u => Nat.not_le_of_lt (each x) ((a x).mpr (u.2 x b)))

namespace Same
variable {o r : Order D} {v : o.Profile} {w : r.Profile} (a : o.Same r v w)
include a

theorem flip : r.Same o w v :=
  ⟨fun i j e => (a.low j i e.symm).symm,fun i j e => (a.high j i e.symm).symm⟩

theorem body_sub : Sub (o.bodies v) (r.bodies w) := by
  rintro f (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · obtain ⟨j,e⟩ := o.low_match r i
    exact .inl ⟨j,(a.low i j e).mp h,congrArg Prod.snd e⟩
  · obtain ⟨j,e⟩ := o.high_match r i
    exact .inr ⟨j,(a.high i j e).mp h,congrArg neg (congrArg Prod.snd e)⟩

theorem pre (p : P) : o.prestate p v = r.prestate p w := by
  have eq : o.bodies v = r.bodies w :=
    funext fun f => propext ⟨a.body_sub f,a.flip.body_sub f⟩
  unfold prestate
  rw [eq]

theorem event_imp (e : Event n P) : e.fires o v → e.fires r w := by
  cases e with
  | reach C x y =>
    rintro ⟨i,b,h⟩
    obtain ⟨j,g⟩ := o.low_match r i
    exact ⟨j,g.symm.trans b,(a.low i j g).mp h⟩
  | fail C x =>
    rintro (d|⟨i,b,h⟩)
    · exact Or.inl d
    obtain ⟨j,g⟩ := o.high_match r i
    exact Or.inr ⟨j,g.symm.trans b,(a.high i j g).mp h⟩

theorem event (e : Event n P) : e.fires o v ↔ e.fires r w :=
  ⟨a.event_imp e,a.flip.event_imp e⟩

end Same
end ATL.Hintikka.Tableau.Order
