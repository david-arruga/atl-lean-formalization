import ATL.Complexity.SATSizeClock

/-! A dense scratch prefix points at the first unoccupied cell.
Traversal and erasure depend only on its length. -/
namespace ATL.Complexity.SATDigitPointer
open SATProfileStrip SATProfileAppend DecisionLink TickPath TapeView

def scan (dir : Motion) : Machine 3 1 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q z := if q == 0 || z != .blank then ⟨1,z,dir⟩ else ⟨2,z,.stay⟩

theorem travel (s : Tape 1) (dir : Motion) (i : Int) (d : Nat)
    (dense : ∀ k < d, s (i+(k+1 : Nat)*dir.offset) ≠ .blank)
    (stop : s (i+(d+1 : Nat)*dir.offset) = .blank) :
    Call (scan dir) i s (d+2) true (i+(d+1 : Nat)*dir.offset) s := by
  have move (n : Nat) (le : n ≤ d) :
      Path (scan dir) ⟨0,i,s⟩ (n+1) ⟨1,i+(n+1 : Nat)*dir.offset,s⟩ := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,Int.natCast_one,Int.one_mul]
      exact InputCursor.unchanged (M := scan dir) (p := 0) (q := 1) (m := dir) rfl rfl rfl
    | succ n ih =>
      have q := InputCursor.unchanged (M := scan dir) (p := 1) (q := 1) (m := dir)
        (s := s) (i := i+(n+1 : Nat)*dir.offset) rfl rfl
        (by simp only [scan,bne_iff_ne.mpr (dense n le)]; rfl)
      rw [show i+↑(n+1+1 : Nat)*dir.offset = i+↑(n+1 : Nat)*dir.offset+dir.offset by
        simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]]
      exact join (ih (by omega)) q
  have p := InputCursor.unchanged (M := scan dir) (p := 1) (q := 2) (m := .stay) rfl stop rfl
  rw [Motion.offset,Int.add_zero] at p
  have path := join (move d (Nat.le_refl _)) p
  exact ⟨2,path,rfl⟩

variable (s : Strip) (ok : Symbol.blank ∉ s)
include ok

theorem inside (k : Nat) (lt : k < s.length) : ready s (↑(k+1 : Nat)) ≠ .blank := by
  have h : s[k] ≠ .blank := fun e => ok (e ▸ List.getElem_mem lt)
  simp [ready,tape,lt,h]; omega

theorem seek : Call (scan .right) 0 (ready s) (s.length+2) true (s.length+1 : Nat) (ready s) := by
  simpa only [Motion.offset,Int.mul_one,Int.zero_add] using travel (ready s) .right 0 s.length
    (fun k lt => by simpa only [Motion.offset,Int.mul_one,Int.zero_add] using inside s ok k lt)
    (by simp [Motion.offset,ready,tape])

theorem back : Call (scan .left) (s.length+1 : Nat) (ready s) (s.length+2) true 0 (ready s) := by
  have p := travel (ready s) .left (s.length+1 : Nat) s.length
    (fun k lt => by
      rw [Motion.offset,Int.mul_neg,Int.mul_one,
        show (↑(s.length+1 : Nat) : Int)+ -↑(k+1 : Nat) = ↑(s.length-1-k+1 : Nat) by omega]
      exact inside s ok _ (by omega))
    (by rw [Motion.offset,Int.mul_neg,Int.mul_one,show (↑(s.length+1 : Nat) : Int)+ -↑(s.length+1 : Nat) = 0 by omega]; rfl)
  rw [Motion.offset,Int.mul_neg,Int.mul_one,show (↑(s.length+1 : Nat) : Int)+ -↑(s.length+1 : Nat) = 0 by omega] at p
  exact p

theorem erase : Call SATProfileErase.machine 0 (ready s) (2*s.length+3) true 0 (ready []) := by
  have p := TapeView.right [] (s ++ [.blank]) (M := SATProfileErase.machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have q := SATProfileErase.sweep s [.blank] [] ok (by simp)
  have a := TapeView.stay [] (List.replicate s.length .blank ++ [.blank]) (M := SATProfileErase.machine)
    (p := 2) (q := 3) (x := .blank) (y := .blank) rfl rfl
  rw [← SATProfileErase.empty s.length,ready,← pad (.blank :: s),
    show 2*s.length+3 = 1+(2*s.length+1)+1 by omega]
  exact ⟨3,join (join p q) a,rfl⟩

end ATL.Complexity.SATDigitPointer
