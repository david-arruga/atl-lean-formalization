import ATL.Model.FixedCoalitionTest
import ATL.Model.StrategicDual
import ATL.Model.SignedInclusion

/-! AHKV98 pp. 13–14. The dual next operator for the complement
requires a separate check even in positive normal form. -/
namespace ATL.FixedCoalitionTest

/-- A single negative literal under the dual modality. -/
def dualQuery : Formula Bool Unit := .dualNext complement (.neg (.atom ()))

theorem permitted : dualQuery.SupportedBy (· = A) (· = complement) := ⟨rfl,trivial⟩

theorem dual_iff (d : Bool) :
    (model d).Satisfies dualQuery none ↔ ¬ (model d).Satisfies query none := by
  change (¬ (model d).Satisfies (.next complement (.neg (.neg (.atom ())))) none) ↔ _
  unfold query
  rw [Model.satisfies_next_iff_cpre,Model.satisfies_next_iff_cpre]
  have e : (model d).Satisfies (.neg (.neg (.atom ()))) =
      (model d).Satisfies (.atom ()) := by
    funext u
    exact propext Classical.not_not
  rw [e]

theorem reverse_rows :
    (model true).SimulationFor (model false) (· = A) (fun u v => rel v u) where
  atoms {_ _} h p := (labels h p).symm
  forth := fixed.back

theorem dual_failure :
    rel none none ∧ (system true).Matches (system false) (fun u v => rel v u) A ∧
    (model true).Satisfies dualQuery none ∧ ¬ (model false).Satisfies dualQuery none :=
  ⟨⟨rfl,rfl⟩,ats_both.2,(dual_iff true).mpr right,fun h => (dual_iff false).mp h left⟩

theorem unavoidable_split :
    (model true).Unavoidable complement none (fun path => ¬ (model true).label (path 1) ()) ∧
    ¬ (model false).Unavoidable complement none (fun path => ¬ (model false).label (path 1) ()) :=
  ⟨((model true).satisfies_dualNext complement (.neg (.atom ())) none).mp dual_failure.2.2.1,
    fun h => dual_failure.2.2.2
      (((model false).satisfies_dualNext complement (.neg (.atom ())) none).mpr h)⟩

theorem normal : dualQuery.PositiveNext (· = A) (· = complement) :=
  .dual rfl (.neg ())

/-- The printed move test for A alone can hold even when inclusion
fails in the next-only fragment with the complementary dual operator. -/
theorem separates :
    (model true).PositiveTheory (model false) (· = A) none none ∧
    ¬ (model true).NextInclusion (model false) (· = A) (· = complement) none none := by
  exact ⟨reverse_rows.preserves _ _ _ dual_failure.1,
    fun h => dual_failure.2.2.2 (h dualQuery normal dual_failure.2.2.1)⟩

end ATL.FixedCoalitionTest
