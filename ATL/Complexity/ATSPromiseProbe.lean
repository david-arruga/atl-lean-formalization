import ATL.Complexity.ATSPromiseMask

/-! Local incidence for the fixed coalition choice or any opposing
choice. Quantifying only over in-range proposals avoids reading an
invalid array entry on an out-of-range certificate. -/
namespace ATL.Complexity.ATSPromise.View
open Encoding Listed Listed.Certificate ATSRetained.Family
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {s : X → Source}
  {j : (x : X) → Fin (s x).players.val} {t : (x : X) → Fin (s x).states.val}

theorem inList {q : X → Nat} {xs : (x : X) → List (Fin (q x))} {i : (x : X) → Fin (q x)}
    (v : VectorOf C (A:=fun x => Fin (q x)) (fun _ a => unary a.val) xs)
    (b : Num C (fun x => (i x).val)) :
    Test C (fun x => i x ∈ xs x) := by
  have a : Num (extend v.length) (fun u => ((xs u.1).get u.2).val) := v.current
  apply (Test.someIndex v.length (f:=fun x k => ((xs x).get k).val == (i x).val)
    (Test.bit (equal a (lift v.length b)))).iff
  intro x
  simp only [beq_iff_eq,← Fin.ext_iff]
  exact List.mem_iff_get.symm

theorem byIndex {q : Nat} (xs : List (List (Fin q))) (u : Fin q) (i : Nat) (c : Bool) :
    (test c xs i u).out = true ↔
      ∃ k : Fin xs.length, (c = true → k.val = i) ∧ u ∈ xs.get k := by
  rw [Certificate.test_spec]
  cases c with
  | false =>
    simp only [Bool.false_eq_true,if_false,false_implies,true_and]
    constructor
    · rintro ⟨ys,h,g⟩
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨k,g⟩
    · rintro ⟨k,h⟩
      exact ⟨_,List.get_mem xs k,h⟩
  | true =>
    simp only [if_true,true_implies]
    constructor
    · rintro ⟨ys,e,h⟩
      obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
      exact ⟨⟨i,l⟩,rfl,h⟩
    · rintro ⟨k,rfl,h⟩
      exact ⟨_,List.getElem?_eq_getElem k.isLt,h⟩

theorem probeBit (v : View C s) (b : Num C (fun x => (j x).val))
    (d : Num C (fun x => (t x).val)) {c : X → Bool} {i : X → Nat}
    (m : Bit C c) (a : Num C i) :
    Bit C (fun x => (test (c x) (actions (s x) (s x).start (j x)) (i x) (t x)).out) := by
  let xs := fun x => actions (s x) (s x).start (j x)
  have n := (v.atMenu v.start b).1
  apply Test.toBit
  simp only [byIndex]
  apply Test.someIndex n (f:=fun x k => (c x = true → k.val = i x) ∧ t x ∈ (xs x).get k)
  apply Test.both
  · apply (Test.bit (lift n m)).implies
    exact (Test.bit (equal (index n) (lift n a))).iff (by intro u; simp)
  · have vn : View (extend n) (fun u => s u.1) := v.up n
    have g := vn.atAction (X:=Item (fun x => (xs x).length)) (s:=fun u => s u.1) (i:=fun u => (s u.1).start) (j:=fun u => j u.1)
      (a:=fun u => u.2) (lift n v.start) (lift n b) (index n)
    exact inList (C:=extend n) (q:=fun u => (s u.1).states.val) (i:=fun u => t u.1) g (lift n d)

end ATL.Complexity.ATSPromise.View
