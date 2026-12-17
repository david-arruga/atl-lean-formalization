import ATL.Complexity.SATVoteDigits

/-! Decode signs and targets directly from digits and coalition bits. -/
namespace ATL.Complexity.SATVoteDecode
open Encoding SATVoteSlots SATVoteDigits TypeElimination.Voting
variable {n p m : Nat}

def atSlot (ss : List Word) (i : Nat) := ss[i]?.getD []
def coalition (n : Nat) (ss : List Word) (i : Nat) :=
  Vector.ofFn fun a : Fin n => (atSlot ss i)[3+a.val]?.getD false

def sign (n : Nat) (ss : List Word) (ds : List Nat) (a : Fin n) : Sum Nat Nat :=
  let m := ss.length
  let r := total m ds % m
  let d := ds[a.val]?.getD 0
  if d < m ∨ (coalition n ss r)[a.val] = true then .inl (d % m) else .inr r

def raw (v : Profile n m) (a : Fin n) := (v a).map Fin.val Fin.val

variable (s : List (Slot n p))

theorem lookup (i : Fin s.length) : atSlot (s.map code) i.val = code s[i.val] := by
  simp [atSlot]

theorem coal (i : Fin s.length) : coalition n (s.map code) i.val = s[i.val].1 := by
  rw [coalition,lookup]
  ext a h
  simp [code,SATIntervals.payload,putTree,Nat.add_comm 3 a,List.getElem?_cons_succ,
    List.getElem?_append_left (by simpa using h : a < s[i.val].1.toList.length)]
  rw [getElem?_pos s[i.val].1 a h]; rfl

theorem signed (hm : 0 < s.length) (j : Digits n s.length) :
    sign n (s.map code) (values j) =
      raw (signedVotes (fun i => s[i.val].1) hm j) := by
  funext a
  let r : Fin s.length := ⟨MoveTable.vote s.length s.length j % s.length,Nat.mod_lt _ hm⟩
  simp only [sign,List.length_map,sum,read,Option.getD_some]
  simp only [show coalition n (s.map code) (MoveTable.vote s.length s.length j % s.length) =
    s[r.val].1 from coal s r]
  unfold raw signedVotes
  split <;> split <;> first | rfl | contradiction

end ATL.Complexity.SATVoteDecode
