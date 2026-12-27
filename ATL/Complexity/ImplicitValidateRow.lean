import ATL.Complexity.ImplicitValidateRule

/-! Test all positive menu sizes and the program only after the label width fits. -/
namespace ATL.Complexity.Implicit.Validate
open Encoding Listed ATSPromise ATSRetained.Family Implicit.Stream
open ATSPromise.Checked

theorem positiveIff (w : Word) : Accept Field.positive w ↔ good w = true := by
  constructor
  · rintro ⟨x,r,e⟩
    change w = putHeader x.val [] ++ r at e
    rw [← putHeader_append,List.nil_append] at e
    rw [e]
    exact (header x r).1
  · intro h
    refine ⟨dim w,Count.rest w,?_⟩
    change w = putHeader (dim w).val [] ++ _
    rw [← putHeader_append,List.nil_append]
    exact restore h

theorem menuSuffix {k : Nat} (d : Menus k) (w : Word) :
    pastMenus k ((Field.positive.directory k).bits d ++ w) = w := by
  have t := menuBoundary ((List.finRange k).map d) w
  rw [List.length_map,List.length_finRange,List.flatMap_map] at t
  exact t

theorem rowIff (k p q : Nat) (hp : 0 < p) (w : Word) :
    Accept (Wire.row k p q hp) w ↔ p ≤ w.length ∧
      (∀ i : Fin k, good (pastMenus i.val (w.drop p)) = true) ∧
      Accept (Wire.program k q) (pastMenus k (w.drop p)) := by
  simp only [← positiveIff]
  rw [← every _ menuBoundary,← directory,← pair _ _ menuSuffix,Checked.mask]
  constructor
  · rintro ⟨x,r,e⟩
    let u := ((Field.positive.directory k).pair (Wire.program k q)).bits (x.menus,x.program) ++ r
    change w = (x.labels.toList ++ _) ++ r at e
    rw [List.append_assoc] at e
    have d : w.drop p = u := by
      rw [e]; simpa only [Vector.length_toList] using (List.drop_left (l₁:=x.labels.toList) (l₂:=u))
    rw [d]
    exact ⟨⟨x.labels,e⟩,(x.menus,x.program),r,rfl⟩
  · rintro ⟨⟨v,e⟩,⟨d,a⟩,r,t⟩
    refine ⟨⟨v,d,a⟩,r,?_⟩
    rw [t,← List.append_assoc] at e
    exact e

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}

theorem checkedLine (a : Num C k) (b : Num C p) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept (Wire.row (k x) (p x) (q x) (hp x)) (w x)) := by
  have u : Emit C (fun x => (w x).drop (p x)) := suffix b h (fun _ => false) true
  have d := constant C 0
  have t := Stream.total .menus u d d a d d d
  simp only [rowIff]
  refine Test.both ?_ (Test.both ?_ (checkedProgram a c hk hq t))
  · exact (Test.bit (lt (size h) b)).neg.iff (by intro x; simp)
  · apply Test.all a (f:=fun x i => good (pastMenus i.val ((w x).drop (p x))) = true)
    have z := constant (extend a) 0
    exact Test.bit (dimension (Stream.total .menus (lift a u) z z (index a) z z z)).1

theorem checkedLines (a : Num C k) (b : Num C p) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept ((Wire.row (k x) (p x) (q x) (hp x)).directory (q x)) (w x)) ∧
    Emit C (fun x => pastRows (k x) (p x) (q x) (q x) (w x)) := by
  have z := Address.width c hq
  have l := Address.width a hk
  constructor
  · simp only [directory,every _ (rowBoundary _ _ _ _)]
    apply Test.all c (f:=fun x i =>
      Accept (Wire.row (k x) (p x) (q x) (hp x))
        (pastRows (k x) (p x) (q x) i.val (w x)))
    have g := Stream.total .rows (lift c h) (index c) (lift c b) (lift c a)
      (constant _ 0) (lift c l) (lift c z)
    exact checkedLine (lift c a) (lift c b) (lift c c) (fun u => hk u.1)
      (fun u => hp u.1) (fun u => hq u.1) g
  · exact Stream.total .rows h c b a (constant _ 0) l z

end ATL.Complexity.Implicit.Validate
