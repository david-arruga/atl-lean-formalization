import ATL.Complexity.SATProfileAddress

/-! A digit is exposed as the distance from its separator to the
first zero or the next separator. Both scans preserve the strip. -/
namespace ATL.Complexity.SATProfileRead
open SATProfileStrip SATProfileAddress DecisionLink TickPath

def scan (dir : Motion) : Machine 3 1 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q z := if q == 0 || z == .input true then ⟨1,z,dir⟩ else ⟨2,z,.stay⟩

theorem travel (s : Tape 1) (dir : Motion) (i : Int) (d : Nat)
    (ones : ∀ k < d, s (i+(k+1 : Nat)*dir.offset) = .input true)
    (stop : s (i+(d+1 : Nat)*dir.offset) ≠ .input true) :
    Call (scan dir) i s (d+2) true (i+(d+1 : Nat)*dir.offset) s := by
  have move (n : Nat) (le : n ≤ d) :
      Path (scan dir) ⟨0,i,s⟩ (n+1) ⟨1,i+(n+1 : Nat)*dir.offset,s⟩ := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,Int.natCast_one,Int.one_mul]
      exact InputCursor.unchanged (M := scan dir) (p := 0) (q := 1) (m := dir) rfl rfl rfl
    | succ n ih =>
      have q := InputCursor.unchanged (M := scan dir) (p := 1) (q := 1) (m := dir)
        rfl (ones n le) rfl
      rw [show i+↑(n+1+1 : Nat)*dir.offset = i+↑(n+1 : Nat)*dir.offset+dir.offset by
        simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]]
      exact join (ih (by omega)) q
  have p := InputCursor.unchanged (M := scan dir) (p := 1) (q := 2) (m := .stay)
    (s := s) (i := i+(d+1 : Nat)*dir.offset) rfl rfl (by simp only [scan,beq_eq_false_iff_ne.mpr stop]; rfl)
  rw [Motion.offset,Int.add_zero] at p
  have path := join (move d (Nat.le_refl _)) p
  exact ⟨2,path,rfl⟩

variable (l r : Strip) (w j d : Nat) (ds : List Nat)
  (ok : ∀ u ∈ ds, u ≤ w) (hit : ds[j]? = some d)
local notation "s" => frame l r w ds
local notation "I" => addr l w j
include ok hit

theorem read :
    Call (scan .right) I s (d+2) true (I+1+d : Nat) s := by
  have le := ok d (List.mem_of_getElem? hit)
  have last : s (↑(I+1+d : Nat)) ≠ .input true := by
    by_cases h : d < w
    · rw [cell l r w j d d ds ok hit h,decide_eq_false (Nat.lt_irrefl _)]
      simp
    · have eq : I+1+d = addr l w (j+1) := by unfold addr; rw [Nat.succ_mul]; omega
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
      rw [eq,marker l r w (j+1) ds ok lt]; simp [sep]
  have p := travel s .right I d
    (fun k lt => by
      rw [Motion.offset,Int.mul_one,show (↑I : Int)+↑(k+1 : Nat) = ↑(I+1+k : Nat) by omega,
        cell l r w j k d ds ok hit (by omega),decide_eq_true lt])
    (by rw [Motion.offset,Int.mul_one,show (↑I : Int)+↑(d+1 : Nat) = ↑(I+1+d : Nat) by omega]; exact last)
  rw [Motion.offset,Int.mul_one,show (↑I : Int)+↑(d+1 : Nat) = ↑(I+1+d : Nat) by omega] at p
  exact p

theorem restore :
    Call (scan .left) (I+1+d : Nat) s (d+2) true I s := by
  have le := ok d (List.mem_of_getElem? hit)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have eq : (↑(I+1+d : Nat) : Int)+↑(d+1 : Nat)*Motion.left.offset = I := by
    rw [Motion.offset,Int.mul_neg,Int.mul_one]; omega
  have p := travel s .left (I+1+d : Nat) d
    (fun k hk => by
      rw [Motion.offset,Int.mul_neg,Int.mul_one,
        show (↑(I+1+d : Nat) : Int)+ -↑(k+1 : Nat) = ↑(I+1+(d-1-k) : Nat) by omega,
        cell l r w j _ d ds ok hit (by omega),decide_eq_true (by omega)])
    (by rw [eq,marker l r w j ds ok (by omega)]; simp [sep])
  rw [eq] at p
  exact p

end ATL.Complexity.SATProfileRead
