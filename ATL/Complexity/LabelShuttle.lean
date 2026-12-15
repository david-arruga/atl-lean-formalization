import ATL.Complexity.LabelRestore

/-! Navigation between a candidate bit and the counter fence. The
gap can contain data bits and instruction marks of either polarity. -/
namespace ATL.Complexity.LabelShuttle
open Encoding AtomRegister LabelControl RegionTape DecisionLink TickPath

def free (x : Symbol 21) := x ≠ fence ∧ x ≠ pin false ∧ x ≠ pin true
def gap (s : Tape 21) (i k : Int) := ∀ j, i < j → j < k → free (s j)

variable (s : Tape 21) (i k : Int) (b : Bool)

theorem out (lt : i < k) (clear : gap s i k) (start : s k = fence) :
    let v := write s i (pin b)
    Path machine ⟨0,i,write s i (.input b)⟩ ((k-i).toNat+1) ⟨2,k+1,v⟩ := by
  let v := write s i (pin b)
  let n := (k-i-1).toNat
  have a := alter s i (.input b) (pin b) 0 1 .right (by decide) rfl
  have h := CellSweep.right (M := machine) (p := 1) (s := v) (i+1) n rfl (by
    intro j l u
    have e := (clear j (by omega) (by unfold n at u; omega)).1
    rw [show v j = s j by simp [v,RegionTape.write,show j ≠ i by omega]]
    change (if s j = fence then _ else _) = _
    rw [if_neg e])
  rw [show i+1+n = k by unfold n; omega] at h
  have z := go v k 1 2 .right (by decide) (by
    rw [show v k = fence by simp [v,RegionTape.write,show k ≠ i by omega,start]]; rfl)
  rw [show (k-i).toNat+1 = 1+n+1 by unfold n; omega]
  exact join (join a h) z

def returning (more : Bool) : P := if more then 5 else 6

theorem back (lt : i < k) (clear : gap s i k) (start : s k = fence) (more : Bool) :
    Path machine ⟨returning more,k,write s i (pin b)⟩ ((k-i).toNat+1)
      ⟨if more then 0 else 7,if more then i+1 else i,write s i (.input b)⟩ := by
  let v := write s i (pin b)
  have h := CellSweep.left (M := machine) (p := returning more) (s := v)
    i (k-i).toNat (by cases more <;> rfl) (by
      intro j l u
      rw [show v j = s j by simp [v,RegionTape.write,show j ≠ i by omega]]
      have g : free (s j) ∨ s j = fence := by
        by_cases e : j = k
        · exact .inr (e ▸ start)
        · exact .inl (clear j l (by omega))
      have ne : ¬ (s j = pin false ∨ s j = pin true) := by
        rcases g with ⟨_,x,y⟩ | e
        · simp [x,y]
        · rw [e]; decide
      rw [show machine.transition (returning more) (s j) = retreat more (s j) by cases more <;> rfl]
      rw [retreat,if_neg ne]; rfl)
  rw [show i+((k-i).toNat : Int) = k by omega] at h
  have z := alter s i (pin b) (.input b) (returning more) (if more then 0 else 7)
    (if more then .right else .stay) (by cases more <;> decide)
    (by cases more <;> cases b <;> rfl)
  rw [show i+(if more then Motion.right else .stay).offset =
      (if more then i+1 else i) by cases more <;> simp [Motion.offset]] at z
  exact join h z

end ATL.Complexity.LabelShuttle
