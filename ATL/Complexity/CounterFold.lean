import ATL.Complexity.DigitAgreement

/-! Visit before carry, including the last entry. Overflow resets
the actual digits. The ordinal parameter is a forward field cursor. -/
namespace ATL.Complexity.CounterFold
open Encoding MenuLayout MenuSweep MenuOrdinal

variable {k : Nat} {d : Menus k}

def scan (op : Bool → Bool → Bool) (z : Bool) (read : Digits → Nat → Bool) :
    Nat → Digits → Nat → Bool × Digits
  | 0,ds,_ => (z,ds)
  | fuel+1,ds,i =>
    let now := read ds i
    match inc ds with
    | none => (op now z,reset ds)
    | some es =>
      let tail := scan op z read fuel es (i+1)
      (op now tail.1,tail.2)

theorem exactRange (op : Bool → Bool → Bool) (z : Bool) (read : Digits → Nat → Bool)
    (f : Nat → Bool) (eq : ∀ ds, Ready d ds → read ds (value ds) = f (value ds))
    (fuel : Nat) (ds : Digits) (h : Ready d ds) (enough : entries d - value ds ≤ fuel) :
    scan op z read fuel ds (value ds) =
      ((List.range' (value ds) (entries d - value ds)).foldr (fun i b => op (f i) b) z,fresh d) := by
  induction fuel generalizing ds with
  | zero => have := (bound h).2.1; omega
  | succ fuel ih =>
    rw [scan,eq ds h]
    cases e : inc ds with
    | none =>
      rw [(MenuStream.last h e).1,show reset ds = fresh d from h]
      rfl
    | some es =>
      obtain ⟨r,l⟩ := MenuStream.more h e
      have a := MenuOrdinal.advance ds
      rw [e] at a
      have same : value es = value ds+1 := a.2
      rw [l,List.range'_succ,List.foldr_cons]
      have t := ih es r (by omega)
      rw [same] at t
      simp only [t,same]

theorem complete (op : Bool → Bool → Bool) (z : Bool) (read : Digits → Nat → Bool)
    (f : Nat → Bool) (eq : ∀ ds, Ready d ds → read ds (value ds) = f (value ds))
    (fuel : Nat) (enough : entries d ≤ fuel) :
    scan op z read fuel (fresh d) 0 =
      ((List.range (entries d)).foldr (fun i b => op (f i) b) z,fresh d) := by
  have a := (reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at a
  simpa only [a,Nat.sub_zero,List.range_eq_range'] using
    exactRange op z read f eq fuel (fresh d) (layout d).1 (by omega)

theorem any (f : Nat → Bool) (l : List Nat) :
    l.foldr (fun i b => f i || b) false = l.any f := by
  induction l <;> simp_all

theorem all (f : Nat → Bool) (l : List Nat) :
    l.foldr (fun i b => f i && b) true = l.all f := by
  induction l <;> simp_all

end ATL.Complexity.CounterFold
