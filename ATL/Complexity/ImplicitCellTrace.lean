import ATL.Complexity.ImplicitCellOracle

/-! A stable transcript covers the full two-block width of the actual packet. Invalid sources cannot accept. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSSequential (earlier)
variable {w h : Word} {s : Source} {n : Nat} {p q : Word → Word → Prop}

theorem congrBoth (a : ∀ x y, p x y ↔ q x y) : Both n p ↔ Both n q :=
  exists_congr fun x => and_congr_right (fun _ => forall_congr' fun y => forall_congr' fun _ => a x y)

namespace Rule
variable {R : Rule}

def Stable (R : Rule) (w h : Word) :=
  ∀ r : Nat, r < span w → ∃ (u : Word) (n : Nat), base w ≤ n ∧
    (∀ i, i < r → bit u i = bit h i) ∧
    (bit h r = true ↔ Both n (fun x y => R.task w u x y r))

theorem stable {O : Word → Bool} (v : Implements R O) {a : Fin (span w) → Bool}
    (d : ATSOracleRounds.Replies O w a) : Stable R w (List.ofFn a) := by
  intro r l
  let j : Fin (span w) := ⟨r,l⟩
  refine ⟨List.ofFn (earlier a j),base (packet w a j),?_,?_,?_⟩
  · simp only [base,packet,ATSSequential.input,ATSVerifier.prefixOf,List.length_append,putHeader_length]
    omega
  · intro i e
    have t : i < span w := by omega
    simp [bit,earlier,j,t,e]
  · have g : bit (List.ofFn a) r = a j := by simp [bit,l,j]
    rw [g,← d j]
    exact v w a j

theorem question (a : Stable R (wire s) h) {r : Nat} (g : r < span (wire s)) :
    ∃ (u : Word) (n : Nat), rad s ≤ n ∧ (∀ i, i < r → bit u i = bit h i) ∧
      (bit h r = true ↔ Both n (fun x y => body R s u x y r)) := by
  obtain ⟨u,n,l,b,e⟩ := a r g
  refine ⟨u,n,l,b,e.trans (congrBoth ?_)⟩
  intro x y
  simp [task,wire]

theorem last (a : Stable R (wire s) h) :
    bit h (span (wire s)-1) = true ↔ root s h := by
  have t := spare (wire s)
  obtain ⟨u,n,_,b,e⟩ := question a (r:=span (wire s)-1) (by omega)
  have g : s.start.val < rad s := Nat.lt_trans s.start.isLt (width_lt s)
  have r : root s u ↔ root s h := by
    unfold root rad
    rw [b _ (space (w:=wire s) (size_lt s) (width_lt s) g)]
  rw [e,← fixed n (root s h)]
  exact congrBoth (by intro x y; simp [body,r])

theorem rejected (a : Stable R w h) (g : Wire.decode w = none) :
    ¬ bit h (span w-1) = true := by
  obtain ⟨u,n,_,_,e⟩ := a (span w-1) (by have := spare w; omega)
  rw [e]
  rintro ⟨x,l,t⟩
  obtain ⟨s,b,_⟩ := t x l
  rw [g] at b
  contradiction

end Rule

end ATL.Complexity.Implicit.Cells
