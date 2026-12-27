import ATL.Complexity.ATSPromiseNP

/-! A counterexample to the singleton law is one profile in one row.
The certificate need only give the profile. The row can be found by
enumeration. This argument assumes a parse, but no semantic validity. -/
namespace ATL.Complexity.ATSPromise.Invalid
open Encoding Listed Listed.Certificate ATSRetained.Family View

def meet (r : Listed.Row k p q) (w : Fin k → Nat) (t : Fin q) :=
  (possibleNext r (fun _ => true) w t).out = true

theorem meet_iff (r : Listed.Row k p q) (j : r.Profile) (t : Fin q) :
    meet r (fun i => (j i).val) t ↔ r.common j t := by
  rw [meet,possibleNext,every_spec]
  constructor
  · intro h a
    exact ((probe_spec r (fun _ => true) j t a).mp (h a)).1 rfl
  · intro h a
    exact (probe_spec r (fun _ => true) j t a).mpr ⟨fun _ => h a,j a,h a⟩

def bad (r : Listed.Row k p q) (z : Word) :=
  let w := Guess.positions k z
  (∀ a, w a < (r.menus a).val) ∧ ¬ ∃ t, ∀ u, meet r w u ↔ u = t

theorem unsoundRow (r : Listed.Row k p q) (z : Word) (h : bad r z) : ¬r.Valid := by
  intro valid
  let j : r.Profile := fun a => ⟨Guess.positions k z a,h.1 a⟩
  obtain ⟨t,g⟩ := valid j
  exact h.2 ⟨t,fun u => (meet_iff r j u).trans (g u)⟩

theorem witness (r : Listed.Row k p q) (h : ¬r.Valid) :
    ∃ z, z.length ≤ Listed.choices r.menus ∧ bad r z := by
  obtain ⟨j,d⟩ := Classical.not_forall.mp h
  let f := fun a => (j a).val
  refine ⟨bits (pack f),?_,?_⟩
  · rw [bits_length]
    exact GameBounds.sum_mono _ _ _ (fun a => (j a).isLt)
  · have e : Guess.positions k (bits (pack f)) = f := funext (Guess.invert f)
    simp only [bad,e]
    refine ⟨fun a => (j a).isLt,?_⟩
    rintro ⟨t,g⟩
    exact d ⟨t,fun u => (meet_iff r j u).symm.trans (g u)⟩

variable {X : Type} {C : Context X} {s : X → Source} {z : X → Word}

theorem incidence (v : View C s) (w : Emit C z)
    {t : (x : X) → Fin (s x).states.val} (d : Num C (fun x => (t x).val)) :
    Test C (fun x => meet (rowAt (s x)) (guess (s x) (z x)) (t x)) := by
  simp only [meet,possibleNext,every_spec]
  apply Test.all v.players (f:=fun x j => (probe (rowAt (s x)) (fun _ => true)
      (guess (s x) (z x)) (t x) j).out = true)
  have g := v.up v.players
  exact Test.bit (g.probeBit (X:=Item (fun x => (s x).players.val)) (s:=fun u => s u.1)
    (j:=fun u => u.2) (t:=fun u => t u.1) (index v.players) (lift v.players d)
    (letter _ true) (Guess.read (lift v.players w) (index v.players)))

theorem uniqueAt (v : View C s) (w : Emit C z)
    {t : (x : X) → Fin (s x).states.val} (d : Num C (fun x => (t x).val)) :
    Test C (fun x => ∀ u, meet (rowAt (s x)) (guess (s x) (z x)) u ↔ u = t x) := by
  apply Test.all v.states (f:=fun x u => meet (rowAt (s x)) (guess (s x) (z x)) u ↔ u = t x)
  have a := incidence (X:=Item (fun x => (s x).states.val)) (s:=fun u => s u.1)
    (t:=fun u => u.2) (v.up v.states) (lift v.states w) (index v.states)
  have b : Test (extend v.states) (fun u => u.2 = t u.1) :=
    (Test.bit (equal (index v.states) (lift v.states d))).iff
      (by intro u; simp [Fin.ext_iff])
  exact ((a.implies b).both (b.implies a)).iff (by intro u; exact iff_def.symm)

theorem oneRow (v : View C s) (w : Emit C z) : Test C (fun x => bad (rowAt (s x)) (z x)) := by
  have a := uniqueAt (X:=Item (fun x => (s x).states.val)) (s:=fun u => s u.1)
    (t:=fun u => u.2) (v.up v.states) (lift v.states w) (index v.states)
  exact (v.legalAll w).both (Test.someIndex v.states
    (f:=fun x t => ∀ u, meet (rowAt (s x)) (guess (s x) (z x)) u ↔ u = t) a).neg

theorem anyRow (v : View C s) (w : Emit C z) :
    Test C (fun x => ∃ i, bad ((s x).rows i) (z x)) := by
  apply Test.someIndex v.states (f:=fun x i => bad ((s x).rows i) (z x))
  have g := v.up v.states
  have h : View (extend v.states) (fun u => { s u.1 with start := u.2 }) :=
    ⟨g.players,g.atoms,g.states,index v.states,g.data⟩
  exact oneRow h (lift v.states w)

end ATL.Complexity.ATSPromise.Invalid
