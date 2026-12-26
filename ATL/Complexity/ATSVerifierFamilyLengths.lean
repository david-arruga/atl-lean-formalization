import ATL.Complexity.ATSVerifierFamilyBatch
import ATL.Complexity.ATSVerifierFamilyProjection

/-! Any certificate length from zero through p is allowed. Only
lengths are enumerated. The Boolean witness itself remains free.
All branches use the same deterministic machine and horizon. -/
namespace ATL.Complexity.ATSVerifier.Family.Bounded
open Encoding ATSClauses
variable {n a : Nat} (M : Machine n a)

theorem fits (n a H p : Nat) (i : Fin (p+1)) :
    count n a H i.val ≤ count n a H p :=
  Nat.add_le_add_right (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) _

def generateAll (H p : Nat) (w : Word) :
    Guarded.Bill (CNF.Form ((p+1) + count n a H p)) :=
  Choice.writer (s := fun i : Fin (p+1) => count n a H i.val)
    (fits n a H p) (fun i => generate M H i.val w)

def Witness (H p : Nat) (w : Word) :=
  ∃ z : Word, z.length ≤ p ∧ M.observe (pair w z) H = some true

theorem generate_iff (H p : Nat) (w : Word) (fit : 2*w.length+1+p ≤ H) :
    CNF.Sat (generateAll M H p w).out ↔ Witness M H p w := by
  simp only [generateAll,Choice.writer_out,generate_out,Choice.correct]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨z,l,e⟩ := (correct M H i.val w (by omega)).mp h
    exact ⟨z,by omega,e⟩
  · rintro ⟨z,h,e⟩
    refine ⟨⟨z.length,Nat.lt_succ_of_le h⟩,?_⟩
    exact (correct M H z.length w (by omega)).mpr ⟨z,rfl,e⟩

theorem shape (H p : Nat) (w : Word) :
    let f := (generateAll M H p w).out
    f.length = (p+1)*clauses n a H + 1 ∧
    CNF.occurrences f = (p+1)+(p+1)*(clauses n a H + literals n a H) := by
  simp only [generateAll,Choice.writer_out,generate_out]
  exact Choice.combine_size _ _ _ _ (fun i => formula_length M H i.val w)
    (fun i => formula_literals M H i.val w)

theorem bill (H p : Nat) (w : Word) (fit : 2*w.length+1+p ≤ H) :
    (generateAll M H p w).cost ≤ (17*(factor n a * (H+1)^2)+17)*(p+1)+8 := by
  obtain ⟨_,c,l,_⟩ := all_bounds M H p w fit
  apply Choice.writer_cost
  · exact fun i => generate_bound M H i.val w (by omega)
  · intro i
    rw [generate_out,formula_length]
    exact c
  · intro i
    rw [generate_out,formula_literals]
    exact l

def multiplier (n a : Nat) := 48 * factor n a

theorem summary (H p : Nat) (w : Word) (fit : 2*w.length+1+p ≤ H) :
    let t := generateAll M H p w
    let b := multiplier n a * (H+1)^3
    CNF.variables t.out ≤ b ∧ CNF.count t.out ≤ b ∧ t.cost ≤ b := by
  let B := factor n a * (H+1)^2
  obtain ⟨m,c,l,_⟩ := all_bounds M H p w fit
  obtain ⟨e,g⟩ := shape M H p w
  obtain ⟨y,z⟩ := CNF.counts (generateAll M H p w).out
  rw [e,g] at y z
  have t := bill M H p w fit
  have b : B ≤ B*(H+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  have f : p+1 ≤ H+1 := by omega
  have i : (p+1) * clauses n a H ≤ B*(H+1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul c f
  have j : (p+1) * literals n a H ≤ B*(H+1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul l f
  have u := Nat.mul_le_mul_left B f
  have eq : multiplier n a * (H+1)^3 = 48*(B*(H+1)) := by
    rw [multiplier,Nat.pow_succ _ 2,Nat.mul_assoc 48,← Nat.mul_assoc (factor n a)]
  rw [Nat.mul_add (p+1)] at y z
  rw [Nat.add_mul,Nat.mul_assoc 17] at t
  dsimp only
  rw [eq]
  have q : p+1 ≤ B := Nat.le_trans (Nat.le_add_right ..) m
  unfold B at *
  omega

end ATL.Complexity.ATSVerifier.Family.Bounded
