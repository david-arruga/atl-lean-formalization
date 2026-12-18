import ATL.Complexity.HardAddressWord

/-! Inspect a live input index and dispatch on both the head annotation
and the optional input bit. The lookup rewinds the input cursor. -/
namespace ATL.Complexity.HardRowProbe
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

def probe (K : Option Bool → Routine) :=
  Control.branch HardRowCopy.program fun _ =>
    ProbeDispatch.Branch.routine (InputLookup.step 1) K

def inspect (K : Bool → Option Bool → Routine) :=
  Control.branch (call false 2) fun zero => probe (K zero)

variable {f : Bool}

theorem run (s : RowState c k w t j x 0) (K : Option Bool → Routine)
    (arm : Call I G (K w[x]?) t u f xs) : Call I G (probe K) t u f xs := by
  obtain ⟨mid,go,st,F⟩ := HardRowCopy.run s
  obtain ⟨ds,len,stored,val⟩ := st.copy
  obtain ⟨v,scan,_,zero,E⟩ := InputLookup.lookup I (by decide : 6 < 7)
    (by decide) st.valid len stored
  have clear : Read c w v 6 0 := ⟨_,List.length_replicate,zero,Transfer.zeros _⟩
  have eq : v = t := by
    funext q
    by_cases out : Transfer.Outside B W q
    · exact (E q out out).trans (F q out out)
    · exact HardRowCopy.agree s.copy clear out
  rw [eq,Fin.val_zero,Nat.zero_add,val] at scan
  exact branch (xs := []) (fun _ => ProbeDispatch.Branch.routine (InputLookup.step 1) K)
    go (LiveProbe.dispatch _ K (b := w[x]?) scan arm)

theorem inspect_run (s : RowState c k w t j x 0) (K : Bool → Option Bool → Routine)
    (arm : Call I G (K (decide (x = 0)) w[x]?) t u f xs) :
    Call I G (inspect K) t u f xs := by
  obtain ⟨ds,len,stored,val⟩ := s.outer
  have test := slot_call (i := I) false s.valid (by decide : 5 < 7)
    (by decide) len stored (Nat.le_refl _)
  have old : layout A ds t = t := stored
  have eq : flag false ds = decide (x = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [zero_iff,val,decide_eq_true_eq]
  rw [updated,test_digits,old,eq] at test
  exact branch (xs := []) (fun zero => probe (K zero)) (quiet test) (run s _ arm)

end ATL.Complexity.HardRowProbe
