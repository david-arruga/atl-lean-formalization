import ATL.Complexity.Circular

/-! Bounded simulation by a finite cycle. The seed uses the unsigned
input positions. Signed coordinates enter only in the correctness proof. -/
namespace ATL.Complexity.Machine
open Circular

variable {n a : Nat} (M : Machine n a)

def circle (H : Nat) (w : List Bool) : Layout (Index H) n a where
  left := Circular.left
  right := Circular.right
  seed i := (M.initial w).row i.val

def circularRun (H : Nat) (w : List Bool) : Nat → Index H → Cell n a
  | 0 => (M.circle H w).seed
  | t+1 => fun i =>
    let r := circularRun H w t
    M.localRule (r (left i)) (r i) (r (right i))

variable {H t : Nat} {w : List Bool}

theorem outside_blank (hw : w.length ≤ H) (ht : t ≤ H) {z : Int} (hz : Outside H z) :
    (M.run w t).row z = ⟨.blank,none⟩ := by
  unfold Outside at hz
  have := M.head_bound w t
  have ne : z ≠ (M.run w t).head := by omega
  simp only [Config.row, if_neg ne]
  rw [M.tape_outside w t z (by omega), initialTape_blank w z (by omega)]

theorem circle_seed (hw : w.length ≤ H) (i : Index H) :
    (M.circle H w).seed i = (M.initial w).row (pos i) := by
  change (M.run w 0).row i.val = (M.run w 0).row (pos i)
  have := i.isLt
  unfold pos
  split
  · rfl
  · unfold width at *
    have neg : (i.val : Int) - ↑(4 * (H + 1)) < 0 := by omega
    change (⟨initialTape w i.val, if (i.val : Int) = 0 then some M.start else none⟩ : Cell n a) =
      ⟨initialTape w ((i.val : Int) - ↑(4 * (H + 1))),
        if (i.val : Int) - ↑(4 * (H + 1)) = 0 then some M.start else none⟩
    rw [initialTape_blank w _ (Or.inr (by omega)), initialTape_blank w _ (Or.inl neg)]
    split <;> split <;> first | rfl | omega

private theorem neighbour_eq (hw : w.length ≤ H) (ht : t ≤ H) {x y : Int}
    (h : x = y ∨ (Outside H x ∧ Outside H y)) :
    (M.run w t).row x = (M.run w t).row y := by
  rcases h with rfl | ⟨hx,hy⟩
  · rfl
  · rw [M.outside_blank hw ht hx, M.outside_blank hw ht hy]

/-- Equality at every address, including those outside the visited region. -/
theorem circularRun_eq (hw : w.length ≤ H) (ht : t ≤ H) (i : Index H) :
    M.circularRun H w t i = (M.run w t).row (pos i) := by
  induction t generalizing i with
  | zero => exact M.circle_seed hw i
  | succ t ih =>
    have le := Nat.le_of_succ_le ht
    rw [circularRun, run, ← update_row]
    dsimp only [update]
    rw [ih le, ih le, ih le, M.neighbour_eq hw le (left_boundary i),
      M.neighbour_eq hw le (right_boundary i)]

theorem circularRun_addr (hw : w.length ≤ H) (ht : t ≤ H) {z : Int}
    (lo : -(H : Int) ≤ z) (hi : z ≤ H) :
    M.circularRun H w t (addr H z) = (M.run w t).row z := by
  rw [M.circularRun_eq hw ht, pos_addr lo hi]

theorem circularRun_blank (hw : w.length ≤ H) (ht : t ≤ H) (i : Index H)
    (hi : Outside H (pos i)) : M.circularRun H w t i = ⟨.blank,none⟩ := by
  rw [M.circularRun_eq hw ht, M.outside_blank hw ht hi]

private theorem head_pos (w : List Bool) (ht : t ≤ H) :
    pos (addr H (M.run w t).head) = (M.run w t).head := by
  have := M.head_bound w t
  exact pos_addr (by omega) (by omega)

/-- Exactly one marked address, carrying the original control. -/
theorem circularRun_control (hw : w.length ≤ H) (ht : t ≤ H) (i : Index H) :
    (M.circularRun H w t i).control =
      if i = addr H (M.run w t).head then some (M.run w t).control else none := by
  rw [M.circularRun_eq hw ht]
  have e : pos i = (M.run w t).head ↔ i = addr H (M.run w t).head :=
    ⟨fun h => pos_injective (h.trans (M.head_pos w ht).symm),
      fun h => h.symm ▸ M.head_pos w ht⟩
  simp [Config.row, e]

theorem circle_claim_iff (H : Nat) (w : List Bool) (t : Nat) (i : Index H) (x : Cell n a) :
    (M.circle H w).Claim M t i x ↔ M.circularRun H w t i = x :=
  (M.circle H w).claim_iff M (M.circularRun H w) rfl (fun _ _ => rfl) t i x

theorem circle_line_claim (hw : w.length ≤ H) (ht : t ≤ H) (i : Index H) (x : Cell n a) :
    (M.circle H w).Claim M t i x ↔ (M.line w).Claim M t (pos i) x := by
  rw [circle_claim_iff, M.circularRun_eq hw ht, line_claim_iff]

theorem circle_reports_iff (hw : w.length ≤ H) (ht : t ≤ H) (b : Bool) :
    (M.circle H w).Reports M t b ↔ M.observe w t = some b := by
  rw [← line_reports_iff]
  constructor
  · rintro ⟨i,s,q,h,e⟩
    exact ⟨pos i,s,q,(M.circle_line_claim hw ht i _).mp h,e⟩
  · rintro ⟨z,s,q,h,e⟩
    have hz := ((M.marked_claim_iff ..).mp h).2.1
    subst z
    refine ⟨addr H (M.run w t).head,s,q,(M.circle_line_claim hw ht _ _).mpr ?_,e⟩
    rw [M.head_pos w ht]
    exact h

theorem circle_reports_firstHalt (hw : w.length ≤ H) (ht : t ≤ H) (b : Bool) :
    (M.circle H w).Reports M t b ↔ ∃ s ≤ t, M.FirstHalt w s b := by
  rw [M.circle_reports_iff hw ht, observe_iff]

theorem DecidesWithin.circular_accepts {M : Machine n a} {L : Language} {T : Nat → Nat}
    (h : M.DecidesWithin L T) (hw : w.length ≤ H) (le : T w.length ≤ H) :
    (M.circle H w).Reports M H true ↔ L w := by
  rw [M.circle_reports_iff hw (Nat.le_refl H), h.accepts w le]

theorem DecidesWithin.circular_rejects {M : Machine n a} {L : Language} {T : Nat → Nat}
    (h : M.DecidesWithin L T) (hw : w.length ≤ H) (le : T w.length ≤ H) :
    (M.circle H w).Reports M H false ↔ ¬ L w := by
  rw [M.circle_reports_iff hw (Nat.le_refl H), h.rejects w le]

end ATL.Complexity.Machine
