import ATL.Complexity.HardAddressStep

/-! The shifting copy represents the unprinted high bits. At the end
it is zero because every listed input address fits the position field. -/
namespace ATL.Complexity.HardAddressLoop
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w
open HardLiveAtom
open HardCompose HardTriple HardRules
variable {x y : Nat} {v : Tape}
local notation "B" => offset c 6 w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardRowBank
open HardAddressStep

def remaining (n a k : Nat) (w : Word) (x j : Nat) :=
  (List.range' j (span k w.length+2-j)).flatMap fun l => part n a k w l (x.testBit l)

def High (x j y : Nat) := ∀ l, y.testBit l = x.testBit (j+l)

theorem shift (h : High x j y) : High x (j+1) (y/2) := by
  intro l
  rw [← Nat.testBit_succ,h,show j+(l+1) = j+1+l by omega]

theorem exhausted (h : High x j y) (fit : x < 2^j) : y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right j l))),Nat.zero_testBit]

theorem step (s : RowState c k w t j x y) (room : Room n a k c w)
    (lt : j < D+2) (h : High x j y) :
    ∃ v, Call I G (program n a k) t v (decide (j+1 = D+2)) (part n a k w j (x.testBit j)) ∧
      RowState c k w v (j+1) x (y/2) ∧ Frame c w t v := by
  obtain ⟨u,go,st,F⟩ := emit s room lt
  obtain ⟨v,inc,st',E⟩ := increment st (by unfold Room count at room; omega) lt
  have total := branch (fun _ => (HardAddressStep.next k).farther.farther) go inc
  rw [List.append_nil,h] at total
  exact ⟨v,total,st',fun q a b => (E q a a).trans (F q b b)⟩

theorem suffix (room : Room n a k c w) (fit : x < 2^(D+2))
    (s : RowState c k w t j x y) (lt : j < D+2) (h : High x j y) :
    ∃ v, Call I G (RegisterLoop.untilTrue (program n a k)) t v true (remaining n a k w x j) ∧
      RowState c k w v (D+2) x 0 ∧ Frame c w t v := by
  unfold remaining
  induction rem : D+2-j using Nat.strongRecOn generalizing t j y with
  | ind r ih =>
    obtain ⟨v,run,mid,F⟩ := step s room lt h
    rw [show r = (D+2-(j+1))+1 by omega,List.range'_succ,List.flatMap_cons]
    by_cases hit : j+1 = D+2
    · rw [decide_eq_true hit] at run
      rw [show D+2-(j+1) = 0 by omega,List.range'_zero,List.flatMap_nil,List.append_nil]
      have endCopy := exhausted (shift h) (by rwa [hit])
      rw [hit,endCopy] at mid
      exact ⟨v,last run,mid,F⟩
    · rw [decide_eq_false hit] at run
      obtain ⟨v',tail,done,E⟩ := ih (D+2-(j+1)) (by omega) mid (by omega) (shift h) rfl
      exact ⟨v',more run tail,done,fun q a b => (E q a b).trans (F q a b)⟩

end ATL.Complexity.HardAddressLoop
