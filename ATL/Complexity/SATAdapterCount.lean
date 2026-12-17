import ATL.Complexity.SATAdapterTape

/-! Count preceding retained requests while holding the source
address on a separate pin. Starting at the input end counts all slots. -/
namespace ATL.Complexity.SATAdapterCount
open Encoding SATCanvas SATAdapterTape SATAdapterTracks SATRankOrder SATPins
open DecisionLink DecisionSeq DecisionCycle

variable {q : Nat} (M : Machine q G)
def cycle := loop (stop SATAdapterTape.width true)
  (follow (row SATRegisterTape.previous) (visit .secondEnd M))
def price (n : Nat) := SATRankPrevious.budget n+12*n+56
def budget (n : Nat) := (n+1)*price n

variable (x : FormulaInput) (a b : Ink) (i : Nat) (f : Nat → Aux)
local notation "B" => List.length (encodeFormula x)
local notation "s" => SATRegisterTape.tape x a b (SATLocalRead.anchor i)

def Increments (n : Nat) := ∀ j < n, ∃ t ≤ 10*n+38, Call M 0 (f j) t true 0 (f (j+1))

theorem run (step : Increments M f B) (n j r : Nat) (eq : rank x j = n)
    (hj : j ≤ B) (room : r+n ≤ B) :
    ∃ t ≤ (n+1)*price B, Call (cycle M) j (SATAdapterTape.board (f r) s) t true (-3)
      (SATAdapterTape.board (f (r+n)) s) := by
  induction n generalizing j r with
  | zero | succ n ih =>
    obtain ⟨_,le,l,y,p,post⟩ := SATRankPrevious.call x a j hj
    have d := source (f r) (SATChildQueries.parent (SATQueryTape.stack x b (SATLocalRead.anchor i)) p)
    rw [Nat.succ_mul]
    cases y
    · obtain ⟨rfl,z⟩ := post
      first
      | omega
      | exact ⟨_,by unfold price; omega,DecisionCycle.done (stopped _ _ true)
          (fail (visit .secondEnd M) d)⟩
    · obtain ⟨u,rfl,lt,_,h⟩ := post
      first
      | omega
      | obtain ⟨_,hu,m⟩ := step r (by omega)
        obtain ⟨_,hv,v⟩ := around x a b (k := .secondEnd) (SATLocalRead.anchor i) rfl u (by omega) m
        obtain ⟨_,hb,z⟩ := ih u (r+1) (by omega) (by omega) (by omega)
        rw [show r+(n+1) = r+1+n by omega]
        exact ⟨_,by unfold price at hb ⊢; omega,again (stopped _ _ true) (pass d v) z⟩

theorem call (step : Increments M f B) (j : Nat) (le : j ≤ B) :
    ∃ t ≤ budget B, Call (cycle M) j (SATAdapterTape.board (f 0) s) t true (-3)
      (SATAdapterTape.board (f (rank x j)) s) := by
  have cap := Nat.le_trans (SATRegisterLoop.fits x j) le
  obtain ⟨_,ht,p⟩ := run M x a b i f step (rank x j) j 0 rfl le (by omega)
  rw [Nat.zero_add] at p
  exact ⟨_,Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap)),p⟩

end ATL.Complexity.SATAdapterCount
