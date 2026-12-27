import ATL.Complexity.FlatSource

/-! Use the first p+r variables for x and y. Existentially quantified
extensions have the last input block and every tableau variable. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}

open Implicit.Projection
def holds (p r : Nat) (f : CNF.Form m) :=
  ∃ x : Fin p → Bool, ∀ y : Fin r → Bool,
    ∃ v, fixed (p+r) (Flat.union x y) v ∧ CNF.Holds f v

def bits (x : Fin p → Bool) (y : Fin r → Bool) (z : Fin t → Bool) :=
  Flat.union x (Flat.union y z)

theorem pinned (x : Fin p → Bool) (y : Fin r → Bool) (z : Fin t → Bool) :
    fixed (p+r) (Flat.union x y) (bits x y z) := by
  intro i e
  by_cases a : i.val < p
  · simp [bits,Flat.union,a]
  · simp [bits,Flat.union,a,show i.val-p < r by omega]

theorem extend {x : Fin p → Bool} {y : Fin r → Bool} {v : Fin (p+(r+t)) → Bool}
    (h : fixed (p+r) (Flat.union x y) v) :
    ∃ z : Fin t → Bool, bits x y z = v := by
  refine ⟨fun j => v ⟨p+r+j.val,by omega⟩,?_⟩
  funext i
  by_cases l : i.val < p+r
  · exact (pinned x y _ i l).trans (h i l).symm
  · simp only [bits,Flat.union,dif_neg (show ¬i.val < p by omega),dif_neg (show ¬i.val-p < r by omega)]
    apply congrArg v
    apply Fin.ext
    dsimp
    omega

theorem restrict_iff (f : CNF.Form (p+(r+t))) :
    holds p r f ↔ ∃ x : Fin p → Bool, ∀ y : Fin r → Bool, ∃ z : Fin t → Bool, CNF.Holds f (bits x y z) := by
  apply exists_congr
  intro x
  apply forall_congr'
  intro y
  constructor
  · rintro ⟨v,h,g⟩
    obtain ⟨z,rfl⟩ := extend h
    exact ⟨z,g⟩
  · rintro ⟨z,g⟩
    exact ⟨_,pinned x y z,g⟩

open ATSVerifier
variable {n a e H : Nat} {V : Language} (M : Machine n a)

theorem tableau (dec : M.DecidesWithin V (fun n => (n+2)^e))
    (w : Word) (fit : 2*w.length+1+(p+r+k) ≤ H) (clock : (2*w.length+1+(p+r+k)+2)^e ≤ H) :
    holds p r (formula M H (p+r+k) w) ↔
      ∃ x : Word, x.length = p ∧ ∀ y : Word, y.length = r →
        ∃ z : Word, z.length = k ∧ V (prefixOf w ++ (x ++ y ++ z)) := by
  simp only [holds,← accepting M dec w fit clock]
  constructor
  · rintro ⟨x,g⟩
    refine ⟨List.ofFn x,List.length_ofFn,fun y l => ?_⟩
    obtain ⟨v,rfl⟩ := vector r y l
    exact g v
  · rintro ⟨x,l,g⟩
    obtain ⟨u,rfl⟩ := vector p x l
    exact ⟨u,fun y => g _ List.length_ofFn⟩

end ATL.Complexity.FlatSAT
