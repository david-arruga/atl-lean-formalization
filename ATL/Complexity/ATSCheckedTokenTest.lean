import ATL.Complexity.ATSCheckedTreeCorrect

/-! Local token validation uses exact tag equality, a checked
address for atoms and the required mask length for strategic tags. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSRetained.Family

theorem Test.either {X : Type} {C : Context X} {p q : X → Prop}
    (a : Test C p) (b : Test C q) : Test C (fun x => p x ∨ q x) := by
  apply (a.neg.implies b).iff
  intro x
  by_cases h : p x <;> simp [h]

namespace Syntax

def tagAt (a b c : Bool) (w : Word) := w = [a,b,c] ++ w.drop 3

def maskTag (w : Word) :=
  tagAt false true true w ∨ tagAt true false false w ∨ tagAt true false true w

theorem tokenIff (k p : Nat) (w : Word) :
    (∃ d r, Token k p w d r) ↔
    (tagAt false false false w ∧ (Destination.result p (w.drop 3)).isSome = true) ∨
    tagAt false false true w ∨ tagAt false true false w ∨
    (maskTag w ∧ k ≤ (w.drop 3).length) := by
  constructor
  · rintro ⟨d,r,h⟩
    cases h with
    | atom i r =>
      left
      refine ⟨rfl,Option.isSome_iff_exists.mpr ⟨(i,r),?_⟩⟩
      apply ((Listed.Field.dest p).exactRead ..).mpr
      change putIndex i r = putIndex i [] ++ r
      rw [← putIndex_append,List.nil_append]
    | neg => exact .inr (.inl rfl)
    | disj => exact .inr (.inr (.inl rfl))
    | next c r | always c r | «until» c r =>
      exact .inr (.inr (.inr ⟨by unfold maskTag; first | exact .inl rfl | exact .inr (.inl rfl) |
        exact .inr (.inr rfl),by simp⟩))
  · rintro (⟨a,b⟩|a|a|⟨h,b⟩)
    · obtain ⟨⟨i,r⟩,e⟩ := Option.isSome_iff_exists.mp b
      have g := ((Listed.Field.dest p).exactRead ..).mp e
      change w.drop 3 = putIndex i [] ++ r at g
      rw [← putIndex_append,List.nil_append] at g
      rw [a,g]
      exact ⟨_,_,.atom i r⟩
    · rw [a]; exact ⟨_,_,.neg _⟩
    · rw [a]; exact ⟨_,_,.disj _⟩
    · obtain ⟨c,e⟩ := (Checked.mask k _).mp b
      rcases h with a|a|a <;> rw [a,e]
      · exact ⟨_,_,.next c _⟩
      · exact ⟨_,_,.always c _⟩
      · exact ⟨_,_,.until c _⟩

variable {X : Type} {C : Context X} {k p : X → Nat} {w s : X → Word}

theorem tokenTest (a : Num C k) (b : Num C p) (hp : ∀ x, 0 < p x) (h : Emit C w) :
    Test C (fun x => ∃ d r, Token (k x) (p x) (w x) d r) := by
  have v : Emit C (fun x => (w x).drop 3) := suffix (constant C 3) h (fun _ => false) true
  have t (i j l : Bool) : Test C (fun x => tagAt i j l (w x)) :=
    Guess.eqTest h (append (fixed C [i,j,l]) v)
  simp only [tokenIff]
  have z : Test C (fun x => k x ≤ ((w x).drop 3).length) :=
    (Test.bit (lt (size v) a)).neg.iff (by intro x; simp)
  have m : Test C (fun x => maskTag (w x)) :=
    (t false true true).either ((t true false false).either (t true false true))
  exact ((t false false false).both (Test.bit (Destination.read b hp v).1)).either
    ((t false false true).either ((t false true false).either (m.both z)))

theorem localTest (a : Num C k) (b : Num C p) (hp : ∀ x, 0 < p x)
    (h : Emit C w) (g : Emit C s) :
    Test C (fun x => localOK (k x) (p x) (w x) (s x)) := by
  have z := Guess.eqTest g (fixed C [])
  have d := Guess.eqTest h (fixed C [])
  apply ((z.implies d).both (z.neg.implies (tokenTest a b hp h))).iff
  intro x
  by_cases e : s x = [] <;> simp [localOK,e]

end Syntax
end ATL.Complexity.ATSPromise
