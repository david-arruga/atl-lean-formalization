import ATL.Complexity.ATSPromiseProbe

/-! The physical predicate for a valid one-step source. All
certificate words are admitted as inputs to the algorithm. -/
namespace ATL.Complexity.ATSPromise.View
open Encoding Listed Listed.Certificate ATSRetained.Family
variable {X : Type} {C : Context X} {s : X → Source}
  {m : (x : X) → Vector Bool (s x).players.val} {a : (x : X) → Fin (s x).atoms.val}
  {z : X → Word}

def rowAt (b : Source) := b.rows b.start
def guess (b : Source) (w : Word) := Guess.positions b.players.val w

theorem legalAll (v : View C s) (w : Emit C z) :
    Test C (fun x => ∀ j, guess (s x) (z x) j < ((rowAt (s x)).menus j).val) := by
  apply Test.all v.players (f:=fun x j => guess (s x) (z x) j < ((rowAt (s x)).menus j).val)
  have g := v.up v.players
  have n := (g.atMenu (X:=Item (fun x => (s x).players.val)) (s:=fun u => s u.1)
    (i:=fun u => (s u.1).start) (j:=fun u => u.2) g.start (index v.players)).1
  have d := Guess.read (lift v.players w) (index v.players)
  exact (Test.bit (lt d n)).iff (by intro u; exact decide_eq_true_iff)

theorem reachable (v : View C s) (w : Emit C z)
    (f : ∀ x, (s x).formula = .next (m x) (.atom (a x)))
    {t : (x : X) → Fin (s x).states.val} (d : Num C (fun x => (t x).val)) :
    Test C (fun x => (possibleNext (rowAt (s x)) (fun j => (m x)[j.val])
      (guess (s x) (z x)) (t x)).out = true) := by
  simp only [possibleNext,every_spec]
  apply Test.all v.players (f:=fun x j => (probe (rowAt (s x)) (fun j => (m x)[j.val])
      (guess (s x) (z x)) (t x) j).out = true)
  have g := v.up v.players
  have c := bitAt (C:=extend v.players) (n:=fun u => (s u.1).players.val)
    (u:=fun u => m u.1) (i:=fun u => u.2) (lift v.players (v.mask f)) (index v.players)
  exact Test.bit (g.probeBit (X:=Item (fun x => (s x).players.val)) (s:=fun u => s u.1)
    (j:=fun u => u.2) (t:=fun u => t u.1) (index v.players) (lift v.players d)
    c (Guess.read (lift v.players w) (index v.players)))

theorem safeAll (v : View C s) (w : Emit C z)
    (f : ∀ x, (s x).formula = .next (m x) (.atom (a x))) :
    Test C (fun x => ∀ t, (possibleNext (rowAt (s x)) (fun j => (m x)[j.val])
      (guess (s x) (z x)) t).out = true → ((s x).rows t).labels[(a x).val] = true) := by
  apply Test.all v.states (f:=fun x t => (possibleNext (rowAt (s x)) (fun j => (m x)[j.val])
      (guess (s x) (z x)) t).out = true → ((s x).rows t).labels[(a x).val] = true)
  have g := v.up v.states
  have r := g.reachable (X:=Item (fun x => (s x).states.val)) (s:=fun u => s u.1)
    (t:=fun u => u.2) (m:=fun u => m u.1) (a:=fun u => a u.1) (lift v.states w)
    (fun u => f u.1) (index v.states)
  apply r.implies
  exact Test.bit (g.label (X:=Item (fun x => (s x).states.val)) (s:=fun u => s u.1)
    (a:=fun u => a u.1) (i:=fun u => u.2) (lift v.states (v.atom f)) (index v.states))

theorem verifier (v : View C s) (w : Emit C z)
    (f : ∀ x, (s x).formula = .next (m x) (.atom (a x))) :
    Bit C (fun x => (Listed.Certificate.check (rowAt (s x)) (fun j => (m x)[j.val])
      (fun t => ((s x).rows t).labels[(a x).val]) (z x)).out) := by
  apply Test.toBit
  simp only [Guess.valid,accepted]
  exact (Guess.wellformed v.players w).both ((v.legalAll w).both (v.safeAll w f))

end ATL.Complexity.ATSPromise.View
