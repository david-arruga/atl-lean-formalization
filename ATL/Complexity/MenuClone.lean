import ATL.Complexity.RowQuery

/-! Fill a blank reply window from the candidate menu or erase it
after a successful search. The return sweep reads the original track. -/
namespace ATL.Complexity.MenuClone
open PairCell MenuCarry WidthPass DecisionLink TickPath

def machine (erase : Bool) : Machine 3 72 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p z :=
    let (b,x,_) := read z
    if p == 0 then
      if x == guardCell then ⟨1,z,.right⟩
      else ⟨0,pack b x (if erase then .blank else x),.left⟩
    else if x == stopCell then ⟨2,z,.left⟩ else ⟨1,z,.right⟩

def stage (erase : Bool) (m : Bits) (s v : Tape 3) (lo top cut : Int) : Tape 72 :=
  fun i => pack (m i) (s i) (if lo < i ∧ i ≤ top then
    (if decide (cut < i) == erase then .blank else s i) else v i)

variable (erase : Bool) (m : Bits) (s v : Tape 3) (lo top : Int)

theorem projection (cut j : Int) :
    (read (stage erase m s v lo top cut j)).2.1 = s j := by
  rw [stage,unpack]

theorem step (i : Int) (l : lo < i) (h : i ≤ top) (bin : s i = zero ∨ s i = one) :
    Path (machine erase) ⟨0,i,stage erase m s v lo top i⟩ 1
      ⟨0,i-1,stage erase m s v lo top (i-1)⟩ := by
  have ne : s i ≠ guardCell := by rcases bin with e | e <;> rw [e] <;> exact nofun
  have e : (machine erase).tick ⟨0,i,stage erase m s v lo top i⟩ =
      ⟨0,i-1,stage erase m s v lo top (i-1)⟩ := by
    simp [Machine.tick,machine,stage,unpack,ne,Motion.offset,Int.sub_eq_add_neg]
    funext j
    by_cases x : j = i
    · subst j
      cases erase <;> simp [stage,l,h] <;> split <;> first | rfl | omega
    · have eq : (i + -1 < j) ↔ i < j := by omega
      simp [stage,x,eq]
  rw [← e]
  exact TickPath.step rfl

theorem down (n : Nat) (le : lo+n ≤ top) (bin : ∀ i, lo < i → i ≤ top → s i = zero ∨ s i = one) :
    Path (machine erase) ⟨0,lo+n,stage erase m s v lo top (lo+n)⟩ n
      ⟨0,lo,stage erase m s v lo top lo⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    have p := step erase m s v lo top _ (by omega) le (bin _ (by omega) le)
    rw [show lo+((n+1 : Nat) : Int)-1 = lo+n by omega] at p
    simpa only [Nat.add_comm 1 n] using join p (ih (by omega))

end ATL.Complexity.MenuClone
