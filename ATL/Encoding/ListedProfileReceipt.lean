import ATL.Encoding.ListedProfileAccounting

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

/-- Reconstruct the profile counts from one execution. The original
profileCells field already pays for the outer list cells. -/
structure Work where
  nodes : Nat
  options : Nat
  projections : Nat
  deriving Repr, DecidableEq

def meter (m : Mode) (w : Word) : Work :=
  let t := Schedule.execute m w
  let r := t.1.1.report.previous
  let hits := match m with
    | .direct => t.2.external.length
    | .buffered => t.2.internal.length
  ⟨r.profileCells - (r.directories - t.2.pairs),
    r.menuVisits - t.2.pairs,hits - r.directories⟩

theorem previous (m : Mode) (w : Word) :
    (Schedule.execute m w).1.1.report.previous = (Wire.execute w).2 := by
  rw [Schedule.erase,Directory.execute_eq,Header.receipt_eq,Local.erase]
  exact congrArg Prod.snd (compatible w)

theorem meter_source (m : Mode) (x : Source) :
    meter m (encode x) = ⟨nodes x,x.menuEntries,projections .cursor x⟩ := by
  have hd : (Wire.execute (encode x)).2.directories =
      x.states.val*(x.players.val+1) := by rw [process_on]; rfl
  have hn := nodes_eq x
  simp only [meter,previous,encoded,observed,hd,menu_total,profile_total,
    once,projections_eq,per]
  cases m <;> simp only [internal_eq,direct_count,full,prefixOf,Nat.mul_add,Nat.mul_one,Work.mk.injEq] <;> omega

theorem failed_meter (w : Word) (bad : decode w = none) :
    (Wire.execute w).2.profileCells = 0 ∧ (Wire.execute w).2.menuVisits = 0 := by
  have h := (malformed_iff w).mpr bad
  unfold Wire.execute Wire.run at *
  dsimp only
  cases e : (frame.run w).1 with
  | none => exact ⟨rfl,rfl⟩
  | some v =>
    cases v
    simp only [e] at h
    split at h
    · split at h <;> contradiction
    · rename_i no; simp [no]

theorem meter_bad (m : Mode) (w : Word) (bad : decode w = none) :
    meter m w = ⟨0,0,0⟩ := by
  obtain ⟨p,v⟩ := failed_meter w bad
  cases m <;> simp [meter,previous,Schedule.malformed _ _ bad,p,v]

theorem mode_independent (w : Word) : meter .direct w = meter .buffered w := by
  cases e : decode w with
  | none => rw [meter_bad _ _ e,meter_bad _ _ e]
  | some x => rw [(decode_iff ..).mp e,meter_source,meter_source]

end ATL.Encoding.Listed.Wire.Pull.Path
