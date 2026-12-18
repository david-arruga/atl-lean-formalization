import ATL.Complexity.HardMirror

/-! The two nested loops share the same traversal proof. An inner
iteration preserves the enclosing bit index. -/
namespace ATL.Complexity.HardCounter
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank HardCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)

inductive Axis where
  | inner
  | outer

def slot : Axis → Nat
  | .inner => 4
  | .outer => 5

def Live (c k : Nat) (w : Word) (t : Tape) (x j : Nat) : Axis → Prop
  | .inner => RowState c k w t j x 0
  | .outer => RowState c k w t 0 j 0

variable {b : Axis}
theorem info (s : Live c k w t x j b) :
    Valid c 8 w t ∧ Read c w t (slot b) j := by
  cases b <;> unfold Live at s
  · exact ⟨s.valid,s.bank.index⟩
  · exact ⟨s.valid,s.outer⟩

theorem update (s : Live c k w t x j b) (valid : Valid c 8 w u)
    (F : Change c (slot b) w t u) (read : Read c w u (slot b) (j+1)) :
    Live c k w u x (j+1) b := by
  cases b <;> unfold Live at s ⊢ <;> unfold slot at F read
  · have v6 : Valid c 6 w u := fun l h => valid l (by omega)
    have ready := HardRange.below s.bank.ready v6
      (fun q h => F q (.inl (Nat.le_of_lt h)) (.inl (Nat.le_of_lt h)))
    exact ⟨⟨ready,v6,read⟩,valid,keep F (by decide) s.outer,keep F (by decide) s.copy⟩
  · exact ⟨upper s.bank valid (by decide : 4 < 5) F,valid,read,keep F (by decide) s.copy⟩

def inc (b : Axis) := call true (7-slot b)
def clear (b : Axis) := RegisterLoop.untilTrue (InputLookup.step (7-slot b))

theorem increment (s : Live c k w t x j b) (lt : j+1 < 2^W) :
    ∃ u, Call I G (inc b) t u false [] ∧ Live c k w u x (j+1) b ∧
      Change c (slot b) w t u := by
  obtain ⟨v,ds,len,stored,val⟩ := info s
  have h : slot b < 7 := by cases b <;> decide
  have ok : flag true ds = false := by
    cases e : flag true ds with
    | false => rfl
    | true =>
      have bad := (overflow_iff ds).mp e
      rw [len,val] at bad
      omega
  have step := slot_call (i := I) true v h (by decide) len stored (Nat.le_refl _)
  rw [ok] at step
  have F := write len stored (width true ds)
  have valid := valid_update true v (Nat.lt_trans h (by decide)) len
  exact ⟨_,quiet step,update s valid F
    ⟨_,(width true ds).trans len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      (succ_of_no_overflow ds ok).trans (congrArg Nat.succ val)⟩,F⟩

theorem reset (s : Live c k w t x 0 b) (endState : Live c k w u x j b)
    (F : Change c (slot b) w t u) : Call I G (clear b) u t true [] := by
  obtain ⟨v,ds,len,stored,_⟩ := info endState
  have h : slot b < 7 := by cases b <;> decide
  have run := (ClaimInit.countdown I h (by decide) v len stored).execution
  have eq : RegisterLoop.cleared c (slot b) w u = t := by
    funext q
    by_cases out : Transfer.Outside (offset c (slot b) w) W q
    · exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F q out out)
    · exact HardRowCopy.agree (info s).2
        ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _,Transfer.zeros _⟩ out
  rw [eq] at run
  exact quiet run

end ATL.Complexity.HardCounter
