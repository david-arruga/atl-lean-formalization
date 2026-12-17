import ATL.Complexity.SATVariant

/-! Test a pinned candidate against all legal variants at another
address. Invalid prefixes short-circuit before the comparison. -/
namespace ATL.Complexity.SATGroupTest
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATWindow SATVariant

def single (k l : Kind) :=
  invert (seq (ready .right l) (SATDispatch.choose (origin .left) (origin .right) k l))

def all (k : Kind) := seq (single k .plain) (seq (single k .negative)
  (seq (single k .step) (single k .negStep)))

def price (n : Nat) := 2*n+10+SATEntryTest.bound n

variable {x : FormulaInput} {p : Pins} {e : Entry} {j : Nat}
local notation "B" => List.length (encodeFormula x)

def distinct (x : FormulaInput) (e : Entry) (j : Nat) (l : Kind) :=
  !(decide (l ∈ kinds (source x j)) && (key x e == key x ⟨j,l⟩))

theorem one (pos : 0 < x.players) (h : e ∈ entries x) (m : Mark x j)
    (a : p .left = some e.addr) (b : p .right = some j) (l : Kind) :
    Tests x p (single e.kind l) (distinct x e j l) (price B) := by
  apply SATVariant.flip
  have guard := legal b m l
  by_cases r : l ∈ kinds (source x j)
  · obtain ⟨_,u,y⟩ := SATEntryTest.site h
    obtain ⟨_,v⟩ := atMark m
    rw [v.word] at r
    have test := SATDispatch.dispatch pos (start a u.1) (start b v.1) u v y r
    rw [SATEntryTest.clock,← u.word,← v.word] at test
    exact SATGuard.both guard test
  · rw [decide_eq_false r] at guard ⊢
    exact SATGuard.raise (SATGuard.reject _ guard) (Nat.le_add_right ..)

def different (x : FormulaInput) (e : Entry) (j : Nat) :=
  distinct x e j .plain && (distinct x e j .negative &&
    (distinct x e j .step && distinct x e j .negStep))

theorem inspect (pos : 0 < x.players) (h : e ∈ entries x) (m : Mark x j)
    (a : p .left = some e.addr) (b : p .right = some j) :
    Tests x p (all e.kind) (different x e j) (4*price B) := by
  have t := one pos h m a b
  rw [show 4*price B = price B+(price B+(price B+price B)) by omega]
  exact SATGuard.both (t .plain) (SATGuard.both (t .negative)
    (SATGuard.both (t .step) (t .negStep)))

theorem different_iff : different x e j = true ↔ key x e ∉ (groupAt x j).map (key x) := by
  have aux (l : Kind) : distinct x e j l = true ↔
      (l ∈ kinds (source x j) → key x ⟨j,l⟩ ≠ key x e) := by
    simp [distinct]; grind
  simp only [different,Bool.and_eq_true,aux,groupAt,List.map_map,List.mem_map,
    Function.comp_apply,not_exists,not_and]
  constructor
  · rintro ⟨a,b,c,d⟩ l
    cases l <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

end ATL.Complexity.SATGroupTest
