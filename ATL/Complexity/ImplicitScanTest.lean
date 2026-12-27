import ATL.Complexity.ImplicitScanCorrect

/-! Test the finite player address and the full unary terminator.
The action constant is syntax even if it exceeds the menu. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise
open ATSPromise.Syntax (tagAt)
open ATSRetained.Family

def payload (k : Nat) (w : Word) :=
  (Destination.result k w).isSome = true ∧
  (readHeader (w.drop (indexWidth k))).isSome = true

theorem payload_iff (k : Nat) (w : Word) :
    payload k w ↔ ∃ (i : Fin k) (v : Nat) (r : Word), w = putIndex i (putHeader v r) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨⟨i,u⟩,e⟩ := Option.isSome_iff_exists.mp a
    rw [Destination.remaining e] at b
    obtain ⟨⟨v,r⟩,d⟩ := Option.isSome_iff_exists.mp b
    have h := ((Listed.Field.dest k).exactRead ..).mp e
    change w = putIndex i [] ++ u at h
    rw [← putIndex_append,List.nil_append,(readHeader_iff ..).mp d] at h
    exact ⟨_,_,_,h⟩
  · rintro ⟨i,v,r,rfl⟩
    have e : Destination.result k (putIndex i (putHeader v r)) = some (i,putHeader v r) := by
      apply ((Listed.Field.dest k).exactRead ..).mpr
      change putIndex i _ = putIndex i [] ++ _
      rw [← putIndex_append,List.nil_append]
    unfold payload
    rw [Destination.remaining e,e,readHeader_putHeader]
    exact ⟨rfl,rfl⟩

theorem tokenIff (k : Nat) (w : Word) :
    (∃ d r, Token k w d r) ↔
    tagAt false false false w ∨ (tagAt false false true w ∧ payload k (w.drop 3)) ∨
    tagAt false true false w ∨ tagAt false true true w ∨ tagAt true false false w := by
  rw [payload_iff]
  constructor
  · rintro ⟨d,r,h⟩
    cases h with
    | top => exact .inl rfl
    | atom i v r => exact .inr (.inl ⟨rfl,i,v,r,rfl⟩)
    | neg => exact .inr (.inr (.inl rfl))
    | conj => exact .inr (.inr (.inr (.inl rfl)))
    | disj => exact .inr (.inr (.inr (.inr rfl)))
  · rintro (a|⟨a,i,v,r,b⟩|a|a|a) <;> rw [a]
    · exact ⟨_,_,.top _⟩
    · rw [b]; exact ⟨_,_,.atom i v r⟩
    · exact ⟨_,_,.neg _⟩
    · exact ⟨_,_,.conj _⟩
    · exact ⟨_,_,.disj _⟩

theorem localTest {X : Type} {C : Context X} {k : X → Nat} {w s : X → Word}
    (a : Num C k) (hp : ∀ x, 0 < k x) (h : Emit C w) (g : Emit C s) :
    Test C (fun x => localOK (k x) (w x) (s x)) := by
  have v : Emit C (fun x => (w x).drop 3) := suffix (constant C 3) h (fun _ => false) true
  have t (i j l : Bool) : Test C (fun x => tagAt i j l (w x)) :=
    Guess.eqTest h (append (fixed C [i,j,l]) v)
  obtain ⟨b,_,u⟩ := Destination.read a hp v
  have p : Test C (fun x => payload (k x) ((w x).drop 3)) :=
    (Test.bit b).both (Test.bit (Count.read u).1)
  have f := (t false false false).either (((t false false true).both p).either
    ((t false true false).either ((t false true true).either (t true false false))))
  apply ((Guess.eqTest g (fixed C [])).either f).iff
  intro x
  by_cases e : s x = [] <;> simp only [localOK,e,tokenIff,if_true,if_false,true_or,false_or]

end ATL.Complexity.Implicit.Reader
