import ATL.Encoding.ArrivalCachedWriter

/-! Charges on the actual cached batches. A seek counts every action
passed while reading a coordinate, including on a failed comparison. -/
namespace ATL.Encoding.Listed.Forward.Cache
open Wire.Pull.Path
variable (x : GameInput)

theorem generated : (run x).2.1 ≤ (x.players.val+1)*x.game.transitionCount := by
  rw [fixed,GameBounds.count_eq]
  change ((batches x (Direct.first x)).map Batch.generated).sum ≤ _
  rw [batches,List.map_map]
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (cells (x.rows s).menus) ih

theorem reads : (run x).2.2 =
    ((List.finRange x.states.val).map (work x)).sum := by
  rw [fixed]
  change ((batches x (Direct.first x)).map Batch.reads).sum = _
  simp only [batches,List.map_map,Function.comp_def,reads_eq]

theorem reads_le : (run x).2.2 ≤ x.players.val * Direct.tests x := by
  rw [reads,Direct.tests]
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (read_bound x s) ih

theorem bounded :
    (run x).2.1 ≤ (encodeGame x).length^2 ∧
    (run x).2.2 ≤ (encodeGame x).length^3 := by
  have fit := GameBounds.joint x
  constructor
  · rw [Nat.pow_two]
    exact Nat.le_trans (generated x) (Nat.mul_le_mul (by omega) (by omega))
  · rw [Nat.pow_succ _ 2,Nat.mul_comm]
    exact Nat.le_trans (reads_le x) (Nat.mul_le_mul (by omega) (Direct.square x))

def report (w : Word) : Option Word × Nat × Nat :=
  match decodeGame w with
  | none => (none,0,0)
  | some g =>
    let r := run g
    (some (Shared.encode r.1),r.2)

theorem erase (w : Word) : (report w).1 = Shared.write w := by
  rw [← same,write,report]
  cases decodeGame w <;> rfl

theorem all_words (w : Word) :
    (report w).2.1 ≤ w.length^2 ∧ (report w).2.2 ≤ w.length^3 ∧
    (∀ v, (report w).1 = some v → v.length ≤ 9*w.length^3) ∧
    (((report w).1.bind Shared.decode).map Shared.expand = (decodeGame w).map output) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [report]
    split
    · exact Nat.zero_le _
    · rename_i g h
      exact Nat.le_trans (bounded g).1 (Nat.le_of_eq (by rw [(decodeGame_iff ..).mp h]))
  · rw [report]
    split
    · exact Nat.zero_le _
    · rename_i g h
      exact Nat.le_trans (bounded g).2 (Nat.le_of_eq (by rw [(decodeGame_iff ..).mp h]))
  · rw [erase,← Direct.write_eq]
    exact fun _ h => Direct.length h
  · rw [erase,Shared.recovered]

end ATL.Encoding.Listed.Forward.Cache
