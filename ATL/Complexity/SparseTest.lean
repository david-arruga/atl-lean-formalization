import ATL.Complexity.SparseLetters

/-! Inspect a sparse stream for two different names. The bounded
quantifiers run over records, never over all indices up to a name. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSRetained.Family
variable {X : Type} {C : Context X} {xs : X → List Word} {v : X → Word}

theorem isName (h : Emit C v) : Test C (fun i => named (v i)) := by
  have a (w : Word) : w[0]? = w.head? := by cases w <;> rfl
  simpa only [named,ATSCell.bit,a] using Test.bit (ATSCell.bitRead h (constant C 0))

theorem pairs (ys : List Word) :
    (∀ i j : Fin ys.length, named (ys.get i) → named (ys.get j) → ys.get i = ys.get j) ↔
    (∀ u v, present ys u → present ys v → u = v) := by
  constructor
  · rintro h u v ⟨mu,nu⟩ ⟨mv,nv⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mu
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mv
    exact h i j nu nv
  · exact fun h i j a b => h _ _ ⟨List.get_mem ..,a⟩ ⟨List.get_mem ..,b⟩

theorem hasName (ys : List Word) :
    (∃ i : Fin ys.length, named (ys.get i)) ↔ ∃ v, present ys v := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,List.get_mem ..,h⟩
  · rintro ⟨v,m,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i,h⟩

theorem policyTest (h : ArrayOf C id xs) (s : Bool) :
    Test C (fun i => acceptable s (xs i)) := by
  let n := ATSRetained.Family.length h
  have x := current (xs:=xs) (code:=id) h
  have a : Test C (fun i => ∃ j, named ((xs i).get j)) :=
    Test.someIndex n (f:=fun i j => named ((xs i).get j)) (isName x)
  have b : Test C (fun i => ∀ j l,
      named ((xs i).get j) → named ((xs i).get l) → (xs i).get j = (xs i).get l) := by
    apply Test.all n (f:=fun i j => ∀ l,
      named ((xs i).get j) → named ((xs i).get l) → (xs i).get j = (xs i).get l)
    have t : ArrayOf (extend n) id (fun z => xs z.1) := lift n h
    let r := ATSRetained.Family.length t
    have y := current (code:=id) t
    have u := lift r x
    exact Test.all r (f:=fun z l => named ((xs z.1).get z.2) →
      named ((xs z.1).get l) → (xs z.1).get z.2 = (xs z.1).get l)
      ((isName u).implies ((isName y).implies (Guess.eqTest u y)))
  have g : Test C (fun _ => s = true) := Test.bit (letter C s)
  exact (b.both (g.implies a)).iff (by intro i; rw [pairs,hasName]; rfl)

end ATL.Complexity.Sparse
