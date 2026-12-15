import ATL.Complexity.PaintBoard

/-! No player-count register in the control. The guard stops the
loop exactly when the last mask read restores the original wheel. -/
namespace ATL.Complexity.PaintLoop
open Encoding PairCell PaintCell DecisionLink DecisionSeq MenuLayout MenuSweep MaskRound
  MenuCarry MaskStream LeftWindow PaintBoard

def machine (du : Bool) (mode : Bool → Bool) := DecisionCycle.loop (stop 72 true) (single du mode)
def unitCost (k D : Nat) := 2*k+6+(2*D+2)+2

variable {k : Nat} (a : Board k) (du : Bool) (mode : Bool → Bool) (m t : Bits)

theorem run (ds : Digits) (i : Int) (u v : Word)
    (h : Has (data a) i (marks ds)) (eq : i-(marks ds).length = base a)
    (le : i ≤ top a) (mask : flags t i ds = v.map mode) (ne : ds ≠ [])
    (len : u.length+v.length = k) :
    ∃ n ≤ ds.length*unitCost k (width a.d),
      Call (machine du mode) (top a) (state a du m t i u v) n true (top a)
        (state a du m t (base a) [] (u ++ v)) := by
  induction ds generalizing i u v with
  | nil => contradiction
  | cons x ds ih =>
    obtain ⟨p,q⟩ := x
    cases v with
    | nil => simp [flags] at mask
    | cons b v =>
      rw [flags,List.map_cons,List.cons.injEq] at mask
      obtain ⟨n,l,g⟩ := PaintBoard.step a du mode m t i u v b p q ds h eq le mask.1
      let j := i-(digit p q).length
      rw [marks,List.length_append,Int.natCast_add] at eq
      have e : j-(marks ds).length = base a := by unfold j; omega
      have lt : j < i := by unfold j; rw [MenuSweep.size]; omega
      rw [List.length_cons] at len
      rw [List.length_cons,Nat.succ_mul]
      have cap : n+2 ≤ unitCost k (width a.d) := by unfold unitCost; omega
      have init := stopped (top a) (state a du m t i u (b::v)) true
      cases ds with
      | nil =>
        cases v with
        | cons => simp [flags] at mask
        | nil =>
          have endPos : i-(digit p q).length = base a := by simpa [marks,j] using e
          rw [endPos,decide_eq_false (by omega : ¬ base a < base a)] at g
          exact ⟨_,by omega,DecisionCycle.done init g⟩
      | cons y ys =>
        cases v with
        | nil => obtain ⟨a,b⟩ := y; simp [flags] at mask
        | cons c cs =>
          have pos : base a < i-(digit p q).length := by
            obtain ⟨w,z⟩ := y
            rw [marks,List.length_append,MenuSweep.size] at e
            unfold j at e
            omega
          rw [decide_eq_true pos] at g
          rw [marks,LeftWindow.append] at h
          obtain ⟨f,r,pth⟩ := ih j (u ++ [b]) (c :: cs) h.2 e (by omega) mask.2
            (by simp) (by simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢; omega)
          rw [List.append_assoc,List.singleton_append] at pth
          exact ⟨_,by omega,DecisionCycle.again init g pth⟩

theorem fullPass (w : Word) (len : w.length = k) (pos : 0 < k)
    (eq : flags t (top a) (fresh a.d) = w.map mode) :
    ∃ n ≤ k*unitCost k (width a.d),
      Call (machine du mode) (top a) (state a du m t (top a) [] w) n true (top a)
        (state a du m t (base a) [] w) := by
  have p := run a du mode m t (fresh a.d) (top a) [] w (full a)
    (by rw [PaintBoard.size]; rfl) (by omega) eq
    (by intro h; have := MenuGeometry.length a.d; rw [h,List.length_nil] at this; omega)
    (by simp [len])
  rw [MenuGeometry.length] at p
  exact p

end ATL.Complexity.PaintLoop
