import ATL.Complexity.ATSVerifierBound

namespace ATL.Complexity.ATSVerifier.Tests
open Circular Encoding ATSClauses.CNF

private def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

/-- Skip the empty source header and halt at tick two. -/
private def inspect : Machine 4 0 where
  start := 0
  answer q := if q.val < 2 then none else some (q.val == 2)
  transition q x :=
    if q.val == 0 then ⟨1,x,.right⟩
    else ⟨if x = .input true then 2 else 3,x,.left⟩

private def satisfies {m : Nat} (f : Form m) (v : Fin m → Bool) : Bool :=
  f.all fun c => c.any fun l => v l.1 == l.2

#guard prefixOf [] == [false]
#guard prefixOf [true,false] == [true,true,false,true,false]
#guard (probe [true,false] 1).out == some false
#guard (probe [true,false] 2).out == none
#guard (probe [true,false] 10000).cost == 10
#guard unpack 2 (fill 2 [true,false]) == [true,false]
#guard (slot 2 [false] (H:=3) 2).val == 1
#guard (slot 2 [false] (H:=3) 3).val == 2
#guard (seed inspect 1 [false] (H:=2) 0 true).symbol == .input false
#guard (seed inspect 1 [false] (H:=2) 1 true).symbol == .input true
#guard (seed inspect 1 [false] (H:=2) 2 true).symbol == .blank
#guard inspect.observe [false,true] 1 == none
#guard inspect.observe [false,true] 2 == some true
#guard inspect.observe [false,false] 2 == some false
#guard (generate (halt true) 1 0 []).out.length == 1792
#guard occurrences (generate (halt true) 1 0 []).out == 7040
#guard (generate (halt true) 1 0 []).out == formula (halt true) 1 0 []
#guard (generate (halt true) 1 0 []).cost ≤ factor 1 0 * 4
#guard satisfies (generate (halt true) 1 0 []).out (actual (halt true) 1 [false] (fill 0 []))
#guard !satisfies (generate (halt false) 1 0 []).out (actual (halt false) 1 [false] (fill 0 []))
#guard !satisfies (generate (halt true) 1 0 []).out (fun _ => false)

example : Sat (formula inspect 2 1 []) :=
  (correct inspect 2 1 [] (by decide)).mpr ⟨[true],rfl,by decide⟩

example : ¬ Sat (formula (halt false) 1 0 []) := by
  rw [correct _ _ _ _ (by decide)]
  rintro ⟨z,h,e⟩
  have : z = [] := List.eq_nil_of_length_eq_zero h
  subst z
  contradiction

example : ¬ Sat (formula inspect 1 0 []) := by
  rw [correct _ _ _ _ (by decide)]
  rintro ⟨z,h,e⟩
  have : z = [] := List.eq_nil_of_length_eq_zero h
  subst z
  contradiction

end ATL.Complexity.ATSVerifier.Tests
