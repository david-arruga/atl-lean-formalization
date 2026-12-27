import ATL.Complexity.ATSPrintIndex

/-! Copy while comparing the two unary counters. The initial transfer
uses the extra symbol in the cardinality to enforce strict inequality.
The same restoration loop reloads the quotients after a division. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack

theorem read (n i u v : Nat) (tail : Word) (le : i ≤ n) :
    Route (cfg .read (unary n) (unary i) 0 0 u v tail) (n+1)
      (cfg (.copy true) (unary 1) [] 0 0 (n+u) (i+v) tail) := by
  induction n generalizing i u v with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp only [Nat.zero_add]
    exact single rfl (by intro j; cases j <;> rfl)
  | succ n ih =>
    cases i with
    | zero =>
      have p : Route (cfg .read (unary (n+1)) [] 0 0 u v tail) 1
          (cfg .read (unary n) [] 0 0 (u+1) v tail) :=
        single rfl (by intro j; cases j <;> rfl)
      rw [show n.succ+u = n+(u+1) by omega]
      exact (p.trans (ih 0 _ v (by omega))).mono (by omega)
    | succ i =>
      have p : Route (cfg .read (unary (n+1)) (unary (i+1)) 0 0 u v tail) 1
          (cfg .read (unary n) (unary i) 0 0 (u+1) (v+1) tail) :=
        single rfl (by intro j; cases j <;> rfl)
      rw [show n.succ+u = n+(u+1) by omega,show i.succ+v = i+(v+1) by omega]
      exact (p.trans (ih i _ _ (by omega))).mono (by omega)

def keep (s : Bool) (x : Nat) := if s then x else 0

theorem copy (s : Bool) (n i x y u v : Nat) (tail : Word) (le : v ≤ u) :
    Route (cfg (.copy s) (unary n) (unary i) x y u v tail) (u+1)
      (cfg (.halfLimit false) (unary (n+keep s u)) (unary (i+keep s v))
        (x+u) (y+v) 0 0 tail) := by
  induction u generalizing n i x y v with
  | zero =>
    obtain rfl : v = 0 := by omega
    simp only [keep,ite_self,Nat.add_zero]
    exact single rfl (by intro j; cases j <;> rfl)
  | succ u ih =>
    cases v with
    | zero =>
      have p : Route (cfg (.copy s) (unary n) (unary i) x y (u+1) 0 tail) 1
          (cfg (.copy s) (unary (n+keep s 1)) (unary i) (x+1) y u 0 tail) := by
        cases s <;> exact single rfl (by intro j; cases j <;> rfl)
      rw [show n+keep s u.succ = n+keep s 1+keep s u by cases s <;> simp [keep] <;> omega,
        show x+u.succ = x+1+u by omega]
      exact (p.trans (ih _ _ _ _ 0 (by omega))).mono (by omega)
    | succ v =>
      have p : Route (cfg (.copy s) (unary n) (unary i) x y (u+1) (v+1) tail) 1
          (cfg (.copy s) (unary (n+keep s 1)) (unary (i+keep s 1)) (x+1) (y+1) u v tail) := by
        cases s <;> exact single rfl (by intro j; cases j <;> rfl)
      rw [show n+keep s u.succ = n+keep s 1+keep s u by cases s <;> simp [keep] <;> omega,
        show i+keep s v.succ = i+keep s 1+keep s v by cases s <;> simp [keep] <;> omega,
        show x+u.succ = x+1+u by omega,show y+v.succ = y+1+v by omega]
      exact (p.trans (ih _ _ _ _ v (by omega))).mono (by omega)

theorem setup (n i : Nat) (tail : Word) (le : i ≤ n) :
    Route (ready .start (n+1) i tail) (2*n+3)
      (cfg (.halfLimit false) (unary (n+1)) (unary i) n i 0 0 tail) := by
  have p : Route (ready .start (n+1) i tail) 1
      (cfg .read (unary n) (unary i) 0 0 0 0 tail) :=
    single rfl (by intro j; cases j <;> rfl)
  have c := copy true 1 0 0 0 n i tail le
  simp only [keep,if_true,Nat.zero_add,show 1+n = n+1 by omega] at c
  exact ((p.trans (read n i 0 0 tail le)).trans c).mono (by omega)

end ATL.Complexity.ATSPrintIndex
