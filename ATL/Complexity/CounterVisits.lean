import ATL.Complexity.CounterSearch

/-! Exact schedule of carry events for an eager fold. Each event has
a local tape implementation. The intervening calls are separate costs. -/
namespace ATL.Complexity.CounterVisits
open Encoding MenuLayout MenuSweep MenuOrdinal DecisionLink TapeView

def visits : Nat → Digits → List Digits
  | 0,_ => []
  | n+1,ds => ds :: match inc ds with
    | none => []
    | some es => visits n es

variable {k : Nat} {d : Menus k} {ds : Digits} {n : Nat}

theorem ranks (h : Ready d ds) (enough : entries d - value ds ≤ n) :
    (visits n ds).map value = List.range' (value ds) (entries d-value ds) ∧
    ∀ es ∈ visits n ds, Ready d es := by
  induction n generalizing ds with
  | zero => have := (bound h).2.1; omega
  | succ n ih =>
    rw [visits]
    cases e : inc ds with
    | none => simp [h,(MenuStream.last h e).1]
    | some es =>
      obtain ⟨r,l⟩ := MenuStream.more h e
      have a := MenuOrdinal.advance ds
      rw [e] at a
      have same : value es = value ds+1 := a.2
      obtain ⟨t,g⟩ := ih r (by omega)
      simp [l,List.range'_succ,t,← same,h]
      exact g

theorem trace (op : Bool → Bool → Bool) (z : Bool) (read : Digits → Nat → Bool)
    (h : Ready d ds) (enough : entries d - value ds ≤ n) :
    (CounterFold.scan op z read n ds (value ds)).1 =
      (visits n ds).foldr (fun es b => op (read es (value es)) b) z := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    rw [CounterFold.scan,visits,List.foldr_cons]
    cases e : inc ds with
    | none => rfl
    | some es =>
      obtain ⟨r,l⟩ := MenuStream.more h e
      have a := MenuOrdinal.advance ds
      rw [e] at a
      have same : value es = value ds+1 := a.2
      simp only [← same,ih r (by omega)]

def tour (d : Menus k) (n : Nat) := visits n (fresh d)

theorem exact (enough : entries d ≤ n) :
    (tour d n).map value = List.range (entries d) ∧
    (tour d n).length = entries d ∧ ∀ es ∈ tour d n, Ready d es := by
  have a := (reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at a
  obtain ⟨u,v⟩ := ranks (d := d) (n := n) (layout d).1 (by omega)
  rw [a,Nat.sub_zero,← List.range_eq_range'] at u
  exact ⟨u,by simpa [tour] using congrArg List.length u,v⟩

theorem physical (enough : entries d ≤ n) (mem : ds ∈ tour d n) (l r : WidthControl.Strip) :
    ∃ t ≤ 2*((Block.positive.seq k).bits d).length+2,
      Call MenuCarry.carry (MenuCall.pos l d) (MenuCall.frame l ds r) t (inc ds).isSome
        (MenuCall.pos l d+1) (MenuCall.frame l (result ds) r) :=
  MenuCall.step l r ((exact enough).2.2 ds mem)

end ATL.Complexity.CounterVisits
