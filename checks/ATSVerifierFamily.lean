import ATL.Complexity.ATSVerifierFamilyBounded

namespace ATL.Complexity.ATSVerifier.Family.Tests
open Encoding ATSClauses ATSOnWords

private def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

private def test {m : Nat} (f : CNF.Form m) (v : Fin m → Bool) : Bool :=
  f.all fun c => c.any fun l => v l.1 == l.2

-- Two branches with incompatible units. The last branch has an empty clause.
private def cases3 (i : Fin 3) : CNF.Form 1 :=
  if i.val = 2 then [[]] else [[(0,i.val == 0)]]

private def one := Choice.combine (s := fun _ : Fin 3 => 1) (m := 1)
  (fun _ => Nat.le_refl _) cases3

#guard !test one (fun _ => false)
#guard !test one (fun _ => true)
#guard test one (fun i => i.val == 0 || i.val == 3)
#guard test one (fun i => i.val == 1)
#guard !test one (fun i => i.val == 2)
#guard !test one (fun i => i.val == 0)

#guard (prepare 0 2 []).out == (1,4)
#guard (prepare 0 2 []).cost == 24
#guard (prepare 1 2 [true,false]).out == (4,16)
#guard (prepare 1 2 [true,false]).cost == 36

private def sample := Bounded.generateAll (halt true) 2 1 []

#guard sample.out.length == 10561
#guard CNF.occurrences sample.out == 52418
#guard sample.cost == 2423444
#guard ATSRecount.dimensionsFee sample.out == 620807
#guard test sample.out (Choice.extend (count 1 0 2 1) (0 : Fin 2)
  (actual (halt true) 2 [false] (fill 0 [])))
#guard test sample.out (Choice.extend (count 1 0 2 1) (1 : Fin 2)
  (actual (halt true) 2 [false] (fill 1 [true])))
#guard !test sample.out (fun _ => false)

/-- The second cell is blank exactly on inputs of length at most one. -/
private def inspect : Machine 4 0 where
  start := 0
  answer q := if q.val < 2 then none else some (q.val == 2)
  transition q x :=
    if q.val == 0 then ⟨1,x,.right⟩
    else ⟨if x = .blank then 2 else 3,x,.stay⟩

private def short : Language := fun w => w.length ≤ 1

private theorem ticks (w : Word) :
    inspect.observe w 2 = some (decide (w.length ≤ 1)) := by
  cases w with
  | nil => rfl
  | cons _ xs => cases xs <;> rfl

private theorem dec : inspect.DecidesWithin short (fun n => (n+2)^1) := by
  apply (Machine.decidesWithin_iff ..).mpr
  intro w
  exact ⟨_,inspect.persists (ticks w) (by simp),decide_eq_true_iff⟩

-- The only possible certificate for the empty source is itself empty.
example : Holds (Bounded.write inspect 0 (exponent 0 1) []).out := by
  obtain ⟨_,_,h,_⟩ := Bounded.project dec 0 []
  exact h.mpr ⟨[],by decide,by unfold short pair; decide⟩

example : ¬ Holds (write inspect 0 (exponent 0 1) []).out := by
  obtain ⟨_,_,h,_⟩ := project dec 0 []
  intro yes
  obtain ⟨z,l,e⟩ := h.mp yes
  simp [short,pair,putHeader_length,l] at e

end ATL.Complexity.ATSVerifier.Family.Tests
