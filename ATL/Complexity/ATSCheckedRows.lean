import ATL.Complexity.ATSCheckedMenu

/-! Validate the label vector before using its tentative end.
Every menu and row boundary is calculated from the original suffix. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family

theorem mask (p : Nat) (w : Word) :
    p ≤ w.length ↔ ∃ v : Vector Bool p, w = v.toList ++ w.drop p := by
  constructor
  · intro l
    exact ⟨⟨(w.take p).toArray,by simp [Nat.min_eq_left l]⟩,by simp⟩
  · rintro ⟨v,e⟩
    have t := congrArg List.length e
    rw [List.length_append,Vector.length_toList] at t
    omega

theorem row (k p q : Nat) (hp : 0 < p) (w : Word) :
    Accept (Wire.row k p q hp) w ↔
      p ≤ w.length ∧ ∀ i : Fin k, Accept (Wire.menu q) (Skip.pastMenus q i.val (w.drop p)) := by
  rw [← every _ (Skip.menuBoundary q),← directory,mask]
  constructor
  · rintro ⟨x,r,e⟩
    let m : Fin k → Wire.Menu q := fun i => ⟨x.moves i,x.positive i⟩
    change w = x.labels.toList ++ ((Wire.menu q).directory k).bits m ++ r at e
    rw [List.append_assoc] at e
    have d : w.drop p = ((Wire.menu q).directory k).bits m ++ r := by
      rw [e]; simpa only [Vector.length_toList] using (List.drop_left (l₁:=x.labels.toList) (l₂:=((Wire.menu q).directory k).bits m ++ r))
    rw [d]
    exact ⟨⟨x.labels,e⟩,m,r,rfl⟩
  · rintro ⟨⟨v,e⟩,m,r,d⟩
    refine ⟨⟨v,fun i => (m i).val,fun i => (m i).property⟩,r,?_⟩
    rw [d,← List.append_assoc] at e
    exact e

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}

theorem checkedRow (a : Num C k) (b : Num C p) (c : Num C q)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept (Wire.row (k x) (p x) (q x) (hp x)) (w x)) := by
  simp only [row]
  apply Test.both
  · exact (Test.bit (lt (size h) b)).neg.iff (by intro x; simp)
  · apply Test.all a (f:=fun x i =>
      Accept (Wire.menu (q x)) (Skip.pastMenus (q x) i.val ((w x).drop (p x))))
    have d := constant (extend a) 0
    have u : Emit C (fun x => (w x).drop (p x)) := suffix b h (fun _ => false) true
    have g := Skip.total .menus (lift a u) d d (index a) d (lift a (Address.width c hq))
    exact (checkedMenu (lift a c) (fun u => hq u.1) g).1

theorem checkedRows (a : Num C k) (b : Num C p) (c : Num C q)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept ((Wire.row (k x) (p x) (q x) (hp x)).directory (q x)) (w x)) ∧
    Emit C (fun x => Skip.pastRows (k x) (p x) (q x) (q x) (w x)) := by
  have z := Address.width c hq
  constructor
  · simp only [directory,every _ (Skip.rowBoundary _ _ _ _)]
    apply Test.all c (f:=fun x i =>
      Accept (Wire.row (k x) (p x) (q x) (hp x))
        (Skip.pastRows (k x) (p x) (q x) i.val (w x)))
    have g := Skip.total .rows (lift c h) (index c) (lift c b) (lift c a)
      (constant _ 0) (lift c z)
    exact checkedRow (lift c a) (lift c b) (lift c c) (fun u => hp u.1) (fun u => hq u.1) g
  · exact Skip.total .rows h c b a (constant _ 0) z

end ATL.Complexity.ATSPromise.Checked
