import ATL.Complexity.ATSCheckedJump

/-! A menu is nonempty even when some or all of its proposals
are empty. Prefix samples are taken independently for each proposal. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family

theorem menu (q : Nat) (w : Word) :
    Accept (Wire.menu q) w ↔
      ((readHeader w).isSome && decide (0 < Count.amount w)) = true ∧
      ∀ i : Fin (Count.amount w),
        Accept (Field.dest q).list (Skip.pastActions q i.val (Count.rest w)) := by
  rw [Bool.and_eq_true,decide_eq_true_eq,← every _ (Skip.actionBoundary q)]
  constructor
  · rintro ⟨⟨xs,pos⟩,r,e⟩
    change w = (Field.dest q).list.list.bits xs ++ r at e
    obtain ⟨h,g⟩ := (list (Field.dest q).list w).mp ⟨xs,r,e⟩
    rw [Skip.form] at e
    have d := Count.fields ((readHeader_iff ..).mpr e)
    exact ⟨⟨h,d.1.symm ▸ pos⟩,g⟩
  · rintro ⟨⟨h,p⟩,g⟩
    obtain ⟨xs,r,e⟩ := (list (Field.dest q).list w).mpr ⟨h,g⟩
    have v := e
    rw [Skip.form] at v
    rw [(Count.fields ((readHeader_iff ..).mpr v)).1] at p
    exact ⟨⟨xs,p⟩,r,e⟩

def afterMenu (q : Nat) (w : Word) :=
  Skip.pastActions q (Count.amount w) (Count.rest w)

theorem menuSuffix {q : Nat} (xs : Wire.Menu q) (w : Word) :
    afterMenu q ((Wire.menu q).bits xs ++ w) = w := by
  change afterMenu q ((Field.dest q).list.list.bits xs.val ++ w) = w
  rw [Skip.form]
  obtain ⟨a,b⟩ := Count.fields (readHeader_putHeader xs.val.length
    (xs.val.flatMap (Field.dest q).list.bits ++ w))
  rw [afterMenu,a,b]
  exact Skip.actionBoundary q xs.val w

variable {X : Type} {C : Context X} {q : X → Nat} {w : X → Word}

theorem checkedMenu (a : Num C q) (pos : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept (Wire.menu (q x)) (w x)) ∧
    Emit C (fun x => afterMenu (q x) (w x)) := by
  obtain ⟨_,b,n,t⟩ := Count.read h
  have z := Address.width a pos
  constructor
  · simp only [menu]
    apply (Test.bit b).both
    apply Test.all n (f:=fun x i =>
      Accept (Field.dest (q x)).list (Skip.pastActions (q x) i.val (Count.rest (w x))))
    have d := constant (extend n) 0
    have v := Skip.total .actions (lift n t) d d d (index n) (lift n z)
    simp only [← success]
    exact Test.bit (checkedProposal (lift n a) (fun u => pos u.1) v).1
  · have d := constant C 0
    exact Skip.total .actions t d d d n z

end ATL.Complexity.ATSPromise.Checked
