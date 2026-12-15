import ATL.Complexity.PreviousMark
import ATL.Complexity.ProgramMarks

/-! The unvisited part of an indexed program. Cells below the delimiter
are unconstrained, so the stack can change between calls. -/
namespace ATL.Complexity.RemainingMarks
open Encoding ProgramIndex PreviousMark DecisionLink

structure Pending (s : Tape 21) (i : Nat) (js : List Nat) : Prop where
  stop : endpoint false (s (-3))
  dense : ∀ k : Int, -3 < k → k < i → (BitTrack.read (s k)).2 ≠ .blank
  exactMarks : ∀ k : Int, -3 < k → k < i →
    ((BitTrack.read (s k)).1 = true ↔ ∃ j ∈ js, k = j)
  below : ∀ j ∈ js, j < i
  ordered : js.Pairwise (· > ·)

variable {s v : Tape 21} {i j : Nat} {js : List Nat}

theorem frame (h : Pending s i js) (keep : ∀ k : Int, -3 ≤ k → k < i → v k = s k) :
    Pending v i js := by
  refine ⟨?_,fun k l u => ?_,fun k l u => ?_,h.below,h.ordered⟩
  · rw [keep (-3) (by omega) (by omega)]; exact h.stop
  · rw [keep k (by omega) u]; exact h.dense k l u
  · rw [keep k (by omega) u]; exact h.exactMarks k l u

theorem done (h : Pending s i []) :
    Call PreviousMark.machine i s (i+4) false (-3) s := by
  have a := seek s i (-3) false (by omega) h.stop (by
    intro k l u
    exact ⟨by simpa using h.exactMarks k l u,h.dense k l u⟩)
  rwa [show ((i : Int)- -3).toNat+1 = i+4 by omega] at a

theorem step (h : Pending s i (j :: js)) :
    Call PreviousMark.machine i s (i-j+1) true j s ∧ Pending s j js ∧ j < i := by
  have lt := h.below j (by simp)
  obtain ⟨lower,ord⟩ := List.pairwise_cons.mp h.ordered
  have hit := (h.exactMarks j (by omega) (by omega)).2 ⟨j,by simp,rfl⟩
  have a := seek s i j true (by omega) ⟨hit,by simp⟩ (by
    intro k l u
    refine ⟨?_,h.dense k (by omega) u⟩
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨r,mem,e⟩ := (h.exactMarks k (by omega) u).1 bad
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := lower r m; omega)
  rw [show ((i : Int)-j).toNat = i-j by omega] at a
  refine ⟨a,⟨h.stop,fun k l u => h.dense k l (by omega),?_,lower,ord⟩,lt⟩
  intro k l u
  rw [h.exactMarks k l (by omega)]
  simp [show k ≠ (j : Int) by omega]

theorem initial (x : GameInput) :
    Pending (result x) (encodeGame x).length (startsAt x).reverse := by
  obtain ⟨ord,range⟩ := OpPositions.ordered (data x).length (Instructions.code x.formula)
  refine ⟨?_,?_,?_,?_,List.pairwise_reverse.mpr ord⟩
  · constructor
    · apply Bool.eq_false_iff.mpr; simp [ProgramMarks.marked_iff]
    · intro _; unfold result IndexPass.output BitTrack.tape; rw [BitTrack.unpack]; rfl
  · intro k l u
    by_cases z : k < 0
    · have e : k = -2 ∨ k = -1 := by omega
      rcases e with rfl | rfl <;> unfold result IndexPass.output BitTrack.tape <;> rw [BitTrack.unpack] <;> simp [Machine.initialTape,AuxHeader.aux]
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
      rw [ProgramMarks.unchanged,Machine.initialTape_get _ _ (by omega)]
      simp
  · intro k _ _
    simp only [ProgramMarks.marked_iff,List.mem_reverse]
  · intro j mem
    have r := (range j (List.mem_reverse.mp mem)).2
    rw [ProgramIndex.split,List.length_append]
    exact Nat.lt_of_lt_of_le r (by simp [OpPositions.bits,Instructions.same_bits,payload])

end ATL.Complexity.RemainingMarks
