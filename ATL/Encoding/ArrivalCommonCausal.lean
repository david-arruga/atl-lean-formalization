import ATL.Encoding.ArrivalCommonMarkerTable

/-! No lookahead past the observed prefix. A trace contains only the
destination tape and the first halt time. The controller and any private
memory may be arbitrary. Input length is not given as advice. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical

theorem Travel.return_bound {x y : Physical.Tape} {n : Nat} (h : Travel x n y) :
    x.head ≤ y.head + n := by
  induction h with
  | refl => simp
  | push _ c ih =>
    have e : -1 ≤ c.motion.offset := by cases c.motion <;> decide
    simp only [move,Int.natCast_succ]; omega

theorem Travel.far {x y : Physical.Tape} {n : Nat} (h : Travel x n y) (j : Int)
    (blank : x.cells j = none) (used : y.cells j ≠ none) :
    2*j ≤ x.head + n + y.head := by
  have limits : y.head ≤ x.head + n ∧
      (y.cells j ≠ none → 2*j ≤ x.head + n + y.head) := by
    clear used
    induction h with
    | refl => exact ⟨by simp,fun ne => (ne blank).elim⟩
    | @push n y h c ih =>
      have delta : -1 ≤ c.motion.offset ∧ c.motion.offset ≤ 1 := by
        cases c.motion <;> decide
      simp only [move,Int.natCast_succ]
      refine ⟨by omega,?_⟩
      intro hj
      by_cases e : j = y.head
      · omega
      · rw [if_neg e] at hj
        have := ih.2 hj
        omega
  exact limits.2 used

structure Online where
  dest : Word → Nat → Physical.Tape
  halt : Word → Nat
  initial : ∀ w, dest w 0 = place []
  steps : ∀ w i n, Travel (dest w i) n (dest w (i+n))
  correct : ∀ w, dest w (halt w) = located w 0
  causal : ∀ w u n, n ≤ w.length →
    dest w n = dest (w ++ u) n ∧ (halt w ≤ n ↔ halt (w ++ u) ≤ n)

namespace Online
variable (A : Online)

theorem inspect_end (w : Word) : w.length < A.halt w := by
  apply Classical.byContradiction
  intro h
  let v := w ++ [true]
  have hi : A.halt w ≤ w.length := by omega
  have hv : A.halt v ≤ A.halt w := (A.causal w [true] _ hi).2.mp (Nat.le_refl _)
  have he : A.halt w = A.halt v := Nat.le_antisymm
    ((A.causal w [true] _ (Nat.le_trans hv hi)).2.mpr (Nat.le_refl _)) hv
  have same : located w 0 = located v 0 := by
    rw [← A.correct,← A.correct v,(A.causal w [true] _ hi).1,he]
  have d := congrArg (fun t : Physical.Tape => t.cells w.length) same
  simp only [(origin w).2.1,(origin v).2.1] at d
  simp [v] at d

theorem remaining (w : Word) (i : Nat) (h : i ≤ w.length) :
    Travel (A.dest w i) (A.halt w - i) (located w 0) := by
  have := A.inspect_end w
  have p := A.steps w i (A.halt w - i)
  rwa [Nat.add_sub_of_le (by omega : i ≤ A.halt w),A.correct] at p

/-- An improvement at any word forces a slowdown at every strict
extension. In particular there is no pointwise faster online copier. -/
theorem penalty (w u : Word) (hu : 0 < u.length)
    (fast : A.halt w < Marker.ticks w) : 2*(w ++ u).length ≤ A.halt (w ++ u) := by
  let v := w ++ u
  let k := v.length - 1
  have len : v.length = w.length + u.length := List.length_append
  have read := A.inspect_end w
  have ext := A.inspect_end v
  have out := A.remaining w w.length (Nat.le_refl _)
  have inbound := out.return_bound
  rw [(origin w).1] at inbound
  have e : A.dest w w.length = A.dest v w.length := (A.causal w u _ (Nat.le_refl _)).1
  rw [e] at inbound
  have pre := A.steps v 0 w.length
  rw [A.initial,Nat.zero_add] at pre
  have empty : (A.dest v w.length).cells k = none := by
    apply Classical.byContradiction
    intro nz
    have d := pre.limits.2 k nz
    unfold Marker.ticks at fast
    unfold k at d
    omega
  have used : (located v 0).cells k ≠ none := by
    rw [(origin v).2.1,List.getElem?_eq_getElem (by unfold k; omega : k < v.length)]
    simp
  have d := (A.remaining v w.length (by omega)).far k empty used
  rw [(origin v).1] at d
  unfold Marker.ticks at fast
  change 2*v.length ≤ A.halt v
  unfold k at d
  omega

end Online
end ATL.Encoding.Listed.Forward.Common.LinearOutput
