import ATL.Complexity.ATSVerifierSize
import ATL.Encoding.GuardedBatch

/-! Indexed writer for the CNF itself. Arithmetic on counters and
numbered variables, including quotient and remainder for product
coordinates, uses one word per index. The machine is a fixed table.
The source is a sequential list. The costs cover the two length
and header passes, initial probes, block traversal, per-clause
construction and the append passes over the lists of clauses.
There is no simulation of this schedule on a one-tape machine here. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding Encoding.Guarded ATSClauses
variable {n a m k H : Nat} {α : Type} (M : Machine n a)

/-- Sequential address selection. A blank is determined at the end
of the list, without walking through the unused tape. -/
def probe : Word → Nat → Bill (Option Bool)
  | [],_ => ⟨none,2⟩
  | b :: _,0 => ⟨some b,3⟩
  | _ :: w,j+1 =>
    let r := probe w j
    ⟨r.out,r.cost+4⟩

theorem probe_spec (u : Word) (j : Nat) :
    (probe u j).out = u[j]? ∧ (probe u j).cost ≤ 4*u.length+3 := by
  induction u generalizing j with
  | nil => exact ⟨rfl,by simp [probe]⟩
  | cons b w ih =>
    cases j with
    | zero => exact ⟨rfl,by simp [probe]⟩
    | succ j =>
      obtain ⟨e,h⟩ := ih j
      simp only [probe,e,List.getElem?_cons_succ,List.length_cons,true_and]
      omega

/-- Each address uses one probe. The remaining fixed tariff covers
the position tests, head marker, witness slot and two literal codes.
The prefix length d is computed once for the two blocks. -/
def initialBill (p d : Nat) (u : Word) (b : Bool) (i : Index H) :
    Bill (List (Literal (count n a H p))) :=
  let r := probe u i.val
  let symbol : Symbol a :=
    match r.out with
    | some c => .input c
    | none => if i.val < d + p then .input b else .blank
  let x : Cell n a := ⟨symbol,if i.val = 0 then some M.start else none⟩
  let j : Fin (p+1) := ⟨min p (i.val-d), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩
  ⟨[(witness n a H j,!b),(fact p 0 i x,true)],r.cost+64⟩

theorem initial_out (p : Nat) (u : Word) (b : Bool) (i : Index H) :
    (initialBill M p u.length u b i).out = startClause M p u b i := by
  simp only [initialBill,(probe_spec ..).1,startClause,seed,slot]
  by_cases h : i.val < u.length
  · rw [List.getElem?_eq_getElem h,dif_pos h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h),dif_neg h]

theorem initial_bound (p : Nat) (u : Word) (b : Bool) (i : Index H) :
    (initialBill M p u.length u b i).cost ≤ 4*u.length+67 := by
  change (probe u i.val).cost + 64 ≤ _
  have := (probe_spec u i.val).2
  omega

/-- The transition tariff includes decoding the product coordinate,
two circular neighbours, three input cells, fixed machine lookups,
the local action and four literal codes. The last block needs only
one cell test and two codes. -/
def transitionBill (p : Nat) (e : Fin H × Index H × ClaimGame.Triple n a) :
    Bill (List (Literal (count n a H p))) :=
  ⟨stepClause M p e,192⟩

def finalBill (p : Nat) (e : Index H × Cell n a) : Bill (List (Literal (count n a H p))) :=
  ⟨finalClause M p e,64⟩

def prepend (c : Numbering α k) (f : α → Bill (List (Literal m)))
    (tail : Bill (CNF.Form m)) : Bill (CNF.Form m) :=
  let r := batch fun i => f (c.decode i)
  ⟨r.out ++ tail.out,r.cost+2*k+1+tail.cost⟩

theorem prepend_out (c : Numbering α k) (f : α → Bill (List (Literal m)))
    (tail : Bill (CNF.Form m)) (g : α → List (Literal m)) (e : ∀ i, (f i).out = g i) :
    (prepend c f tail).out = block c g ++ tail.out := by
  simp only [prepend,batch_out,e,block]

theorem prepend_bound (c : Numbering α k) (f : α → Bill (List (Literal m)))
    (tail : Bill (CNF.Form m)) (b : Nat) (h : ∀ i, (f i).cost ≤ b) :
    (prepend c f tail).cost ≤ (b+6)*k+3+tail.cost := by
  have t := sum_constant (fun i => (f (c.decode i)).cost) b (fun i => h _)
  simp only [prepend,batch_cost,Nat.add_mul]
  omega

end ATL.Complexity.ATSVerifier
