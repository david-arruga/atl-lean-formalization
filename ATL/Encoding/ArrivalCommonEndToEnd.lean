import ATL.Encoding.ArrivalCommonOutputTable
import ATL.Encoding.ArrivalCommonIntermediate

/-! Ordinary readout, including its local control and all physical
passes, from cell zero to cell zero. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Wire.Pull.Project.Expand

/-- Count the dispatch to the compression stage and the transfer to
the new output tape. This is the entire cost after the first gate. -/
def remaining (g : Bare.Game) :=
  1 + Writer.ticks (Bare.table g) + 1 + cost (encode (compact g))

theorem split (g : Bare.Game) : time g = Gate.time (Bare.attach g) + remaining g := by
  unfold time Pipeline.time remaining
  omega

theorem length_le (d : Bare.Table) :
    (encode (compress d)).length ≤ (Bare.encode d).length + d.keys.val := by
  have a := Writer.output_le (RowPass.tableRows d)
  have b : (RowPass.tableRows d).length = d.keys.val := by simp [RowPass.tableRows]
  rw [Writer.input,Writer.output,List.length_append,List.length_append]
  omega

theorem linear_tail (g : Bare.Game) :
    let D := (Bare.encode (Bare.table g)).length
    2 * D ≤ remaining g ∧ remaining g ≤ 76 * D := by
  have a := Writer.tight g
  have b := length_le (Bare.table g)
  have c := Writer.length (Bare.table g)
  dsimp only at *
  unfold remaining cost compact
  omega

theorem tight_tail (cutoff : Nat) :
    (∀ g, remaining g ≤ 1064 * N g ^ 2 * indexWidth (N g)) ∧
    ∃ g, cutoff ≤ N g ∧ N g ^ 2 * indexWidth (N g) ≤ 128 * remaining g := by
  constructor
  · intro g
    have h := Nat.le_trans (linear_tail g).2 (Nat.mul_le_mul_left _ (Writer.upper g))
    rwa [← Nat.mul_assoc,← Nat.mul_assoc,show 76*14 = 1064 by rfl] at h
  · obtain ⟨g,h,b⟩ := (Writer.stage_tight cutoff).2
    exact ⟨g,h,Nat.le_trans b (Nat.mul_le_mul_left _ (by unfold remaining; omega))⟩

theorem comparison (g : Bare.Game) :
    let d := compact g
    let y := Bare.expand (restore d)
    let x := start (Bare.bits g)
    (after (time g) x).tape = located (encode d) 0 ∧
    (∀ n, (after n x).phase = some .done ↔ time g ≤ n) ∧
    time g ≤ 1379 * N g ^ 3 ∧
    (encode d).length ≤ 19 * N g * (indexWidth (N g))^2 ∧
    read (encode d) = some (d,[]) ∧
    restore d = Bare.table g ∧
    d.players = g.players ∧ Sets.Reduced y ∧
    ∃ (ok : y.Valid), ∃ R,
      (Bare.attach g).game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start d.start :=
  ⟨(physical g).1,(physical g).2,cubic g,(Pipeline.comparison g).2.2.2⟩

theorem sharp (n : Nat) :
    let g := Pipeline.single n
    N g ^ 3 ≤ 11^3 * time g ∧ time g ≤ 1379 * N g ^ 3 :=
  ⟨Nat.le_trans (Pipeline.sharp n).1 (Nat.mul_le_mul_left _ (by unfold time; omega)),cubic _⟩

theorem gap (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧ ¬ Active.Varies (Bare.attach g) ∧
      restore (compact g) = Bare.table g ∧
      C * time g < (result (Bare.table g)).length ∧ C * time g < Full.duration g := by
  obtain ⟨g,h,b,o,t⟩ := Full.no_uniform_cube (C*1379) cutoff
  have a := Nat.mul_le_mul_left C (cubic g)
  rw [← Nat.mul_assoc] at a
  exact ⟨g,h,b,exact_table g,Nat.lt_of_le_of_lt a o,Nat.lt_of_le_of_lt a t⟩

end ATL.Encoding.Listed.Forward.Common.LinearOutput
