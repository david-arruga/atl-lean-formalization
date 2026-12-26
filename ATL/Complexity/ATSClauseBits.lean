import ATL.Complexity.ATSClauseSupport
import ATL.Encoding.ListedSetSize

/-! MC-011. Count the bits of the actual listed word, including
labels, repeated proposals, unary headers and the query. This
bound concerns output length. The time to write it is separate. -/
namespace ATL.Complexity.ATSClauses
open Encoding
variable {m n : Nat} (x : Instance m n)

private theorem positions {α : Type} (l : List α) (f : α → Nat) :
    ((List.finRange l.length).map fun i => f (l.get i)).sum = (l.map f).sum := by
  have e : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem
    · simp
    · intro i h hi
      rw [List.getElem_map,List.getElem_finRange]
      rfl
  exact congrArg List.sum ((List.map_map (f := l.get) (g := f)).symm.trans
    (congrArg (List.map f) e))

theorem numbered_weight (s : S n) :
    (row x s).weight ≤ storage (data x (decode s)) := by
  simp only [Listed.Row.weight,Listed.mass,row,storage,data,List.map_map,
    Function.comp_def,List.length_map,menu,name]
  rw [positions (players m) (fun a =>
    ((actions n a).map fun v => (list x (decode s) a v).length).sum)]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  apply GameBounds.sum_mono
  intro a
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  apply GameBounds.sum_mono
  intro v
  exact Nat.le_add_left _ _

theorem numbered_memberships : (numbered x).memberships ≤ total x := by
  simp only [Listed.Source.memberships,Listed.Source.total,numbered,total,table,
    List.map_map,Function.comp_def]
  rw [← positions (states n) (fun s => storage (data x s))]
  exact GameBounds.sum_mono _ _ _ (numbered_weight x)

def bitBudget (m n : Nat) :=
  let q := 8*n+1
  let t := q*(2+(m+1)*(1+(n+2)*(8*n+2)))
  q+2+t*(5+q)+(2+q)+(q+(3+(m+1)+(3+1)))

theorem numbered_bits : (Listed.Wire.encode (numbered x)).length ≤ bitBudget m n := by
  have count := Nat.le_trans (numbered_memberships x) (polynomial x)
  have st : (numbered x).states.val = 8*n+1 := states_length n
  have width : indexWidth (numbered x).states.val ≤ 8*n+1 := by
    rw [st,indexWidth]
    have := Nat.log2_le_self (8*n+1-1)
    omega
  rw [Listed.Sets.split_length]
  unfold bitBudget
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · refine Nat.le_trans (Listed.Sets.estimate _ (legal x)) ?_
      rw [st] at width ⊢
      exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul count (Nat.add_le_add_left width _))
    · change 1 + 1 + (numbered x).states.val * 1 ≤ _
      rw [st,Nat.mul_one]
      exact Nat.le_refl _
  · unfold Listed.Sets.query
    apply Nat.add_le_add width
    change 3+(players m).length+(3+1) ≤ _
    rw [players_length]
    exact Nat.le_refl _

def reductionWord := Listed.Wire.encode (numbered (compact x))

theorem reduction_length : (reductionWord x).length ≤ bitBudget (3*n) n :=
  numbered_bits (compact x)

theorem reduction_correct :
    Listed.Wire.decode (reductionWord x) = some (numbered (compact x)) ∧
    (numbered (compact x)).Valid ∧
    ((M (compact x)).Satisfies (numbered (compact x)).formula.decode
      (numbered (compact x)).start ↔ Satisfiable x) :=
  ⟨Listed.Wire.roundTrip _,legal _,compact_next x⟩

end ATL.Complexity.ATSClauses
