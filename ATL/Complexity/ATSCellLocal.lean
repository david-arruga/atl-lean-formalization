import ATL.Complexity.ATSCellWitness

/-! The local certificate predicate for any supplied mask and any
history window. Re-rooting changes the proof index alone. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed Listed.Certificate ATSPromise ATSRetained.Family

def bit (w : Word) (i : Nat) := w[i]?.getD false
def team (k : Nat) (w : Word) (i : Fin k) := bit w i.val
def region (q b m j : Nat) (h : Word) (i : Fin q) := bit h (slot b m j i.val)

variable {X : Type} {C : Context X} {s : X → Source} {w h z : X → Word}
  {m j b : X → Nat}

theorem bitRead {i : X → Nat} (u : Emit C w) (a : Num C i) :
    Bit C (fun x => bit (w x) (i x)) := lookup u a (fun o => o.getD false)

theorem code {i : X → Nat} (a : Num C b) (d : Num C m) (e : Num C j) (g : Num C i) :
    Num C (fun x => slot (b x) (m x) (j x) (i x)) :=
  plus (plus (product (plus (product d a) e) a) g) (constant C 1)

theorem possible (v : View C s) (c : Emit C w) (a : Emit C z)
    {t : (x : X) → Fin (s x).states.val} (d : Num C (fun x => (t x).val)) :
    Test C (fun x => (possibleNext (View.rowAt (s x)) (team _ (w x))
      (View.guess (s x) (z x)) (t x)).out = true) := by
  simp only [possibleNext,every_spec]
  apply Test.all v.players (f:=fun x i => (probe (View.rowAt (s x)) (team _ (w x))
      (View.guess (s x) (z x)) (t x) i).out = true)
  have g := v.up v.players
  exact Test.bit (g.probeBit (X:=Item (fun x => (s x).players.val)) (s:=fun u => s u.1)
    (j:=fun u => u.2) (t:=fun u => t u.1) (index v.players) (lift v.players d)
    (bitRead (lift v.players c) (index v.players)) (Guess.read (lift v.players a) (index v.players)))

theorem localTest (v : View C s) (c : Emit C w) (a : Emit C z) (u : Emit C h)
    (r : Num C b) (d : Num C m) (e : Num C j)
    {i : (x : X) → Fin (s x).states.val} (l : Num C (fun x => (i x).val)) :
    Test C (fun x => wins ((s x).rows (i x)) (team _ (w x))
      (region _ (b x) (m x) (j x) (h x)) (z x)) := by
  let f := fun x => {s x with start := i x}
  have g : View C f := ⟨v.players,v.atoms,v.states,l,v.data⟩
  simp only [wins,accepted]
  apply (g.legalAll a).both
  apply Test.all g.states (f:=fun x t => (possibleNext (View.rowAt (f x)) (team _ (w x))
      (View.guess (f x) (z x)) t).out = true → region _ (b x) (m x) (j x) (h x) t = true)
  have n := g.states
  apply (possible (X:=Item (fun x => (f x).states.val)) (s:=fun t => f t.1)
    (t:=fun t => t.2) (g.up n) (lift n c) (lift n a) (index n)).implies
  exact Test.bit (bitRead (lift n u) (code (lift n r) (lift n d) (lift n e) (index n)))

end ATL.Complexity.ATSCell
