import ATL.Complexity.ImplicitQuestion

/-! Uniform padding for sequential two-block tests. The existential block must reproduce the pending question before selecting a first witness. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

open ATSOracleTape ATSOracleTape.Adaptive ATSVerifier ATSDialogue

def exponent (d s j : Nat) := max (width d 1) (max (width d s) (width d j)) + 1

theorem room (d s j N : Nat) (q : Word) (l : q.length ≤ ATSOracleTape.clock d N) :
    2*q.length+1+(q.length+2)^s ≤ (N+2)^exponent d s j ∧
    (q.length+2)^j ≤ (N+2)^exponent d s j := by
  let k := max (width d 1) (max (width d s) (width d j))
  have b (i : Nat) (z : width d i ≤ k) :
      2*(q.length+2)^i+1 ≤ (N+2)^k :=
    Nat.le_trans (sufficient d i N q.length l) (Nat.pow_le_pow_right (by omega) z)
  have f := b 1 (Nat.le_max_left ..)
  have g := b s (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  have h := b j (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  rw [Nat.pow_one] at f
  change _ ≤ (N+2)^(k+1) ∧ _ ≤ (N+2)^(k+1)
  have := Nat.mul_le_mul_left ((N+2)^k) (show 2 ≤ N+2 by omega)
  rw [Nat.pow_succ]
  omega

def proposed (x : Word) := (Count.rest x).take (Count.amount x)
def suffixOf (x : Word) := (Count.rest x).drop (Count.amount x)

theorem packed (q u : Word) :
    proposed (prefixOf q ++ u) = q ∧ suffixOf (prefixOf q ++ u) = u := by
  obtain ⟨a,b⟩ := Count.fields (readHeader_putHeader q.length (q ++ u))
  rw [prefix_pair,proposed,suffixOf,a,b,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

def payload (V : Language) (s j : Nat) (x y : Word) :=
  let q := proposed x
  let u := suffixOf x
  (q.length+2)^s ≤ u.length ∧
    V (prefixOf q ++ (u.take ((q.length+2)^s) ++ y.take ((q.length+2)^j)))

def choice (V : Language) (s j : Nat) (R : Result) (x y : Word) :=
  match R with
  | .done b => b = true
  | .test q => q = proposed x ∧ payload V s j x y

theorem pad (w : Word) (n : Nat) (h : w.length ≤ n) :
    ∃ z : Word, z.length = n ∧ z.take w.length = w := by
  exact ⟨w ++ List.replicate (n-w.length) false,by simp; omega,List.take_left⟩

theorem projected {V : Language} {s j : Nat} {O : Word → Bool}
    (spec : ∀ q : Word, O q = true ↔ ∃ x : Word, x.length = (q.length+2)^s ∧
      ∀ y : Word, y.length = (q.length+2)^j → V (prefixOf q ++ (x ++ y)))
    (d N : Nat) (R : Result) (l : ∀ q, R = .test q → q.length ≤ ATSOracleTape.clock d N) :
    response O R = true ↔ Cells.Both ((N+2)^exponent d s j) (choice V s j R) := by
  cases R with
  | done b => exact (Cells.fixed _ _).symm
  | test q =>
    let n := (N+2)^exponent d s j
    obtain ⟨a,b⟩ := room d s j N q (l q rfl)
    change O q = true ↔ Cells.Both n _
    rw [spec]
    constructor
    · rintro ⟨x,h,t⟩
      obtain ⟨z,g,e⟩ := pad x (n-(2*q.length+1)) (by unfold n; omega)
      refine ⟨prefixOf q ++ z,?_,fun y u => ?_⟩
      · rw [List.length_append,prefix_length,g]; unfold n; omega
      · obtain ⟨p,r⟩ := packed q z
        simp only [choice,payload,p,r,← h,e]
        exact ⟨trivial,by unfold n at g; omega,t _ (by rw [List.length_take,u]; exact Nat.min_eq_left b)⟩
    · rintro ⟨x,h,t⟩
      have e : q = proposed x := (t x h).1
      have g : (q.length+2)^s ≤ (suffixOf x).length := by rw [e]; exact (t x h).2.1
      refine ⟨(suffixOf x).take ((q.length+2)^s),by rw [List.length_take,Nat.min_eq_left g],?_⟩
      intro y u
      obtain ⟨z,o,p⟩ := pad y n (by rw [u]; exact b)
      have v := (t z o).2
      unfold payload at v
      simp only [← e,← u,p] at v
      exact v.2

end ATL.Complexity.Implicit.Sequential
