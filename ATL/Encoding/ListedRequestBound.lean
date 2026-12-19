import ATL.Encoding.ListedRequestCompiler

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

theorem size_cap (x : Source) :
    x.states.val*(x.players.val+1) ≤ (encode x).length := by
  have h := Directory.size_input (prefixOf x) (putTree x.formula [])
  rw [Directory.size_eq] at h
  exact h

theorem once_cap (x : Source) : once (prefixOf x) ≤ (encode x).length := by
  have h := size_cap x
  rw [Nat.mul_add,Nat.mul_one] at h
  exact Nat.le_trans (Nat.le_add_right ..) h

theorem full_cap (x : Source) (N : Nat)
    (h : ∀ i, entries (x.rows i).menus ≤ N) :
    full (prefixOf x) ≤ (encode x).length + (encode x).length*N := by
  have ht : profiles (prefixOf x) ≤ x.states.val*N :=
    x.total_le (fun i => entries (x.rows i).menus) N h
  apply Nat.add_le_add (size_cap x)
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  change x.states.val*N*x.players.val ≤ _
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (once_cap x)

def directCap (B : Nat) := B+B*2^(B/2)

theorem direct_bound (x : Source) : full (prefixOf x) ≤ directCap (encode x).length :=
  full_cap x _ (profile_cap (roundTrip x))

theorem valid_bound (x : Source) (h : x.Valid) :
    full (prefixOf x) ≤ (encode x).length + (encode x).length*2^((encode x).length/4) := by
  apply full_cap
  intro i
  exact Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (x.local_choices i) (menus_quarter x h)))

theorem external_length (m : Mode) (w : Word) :
    (execute m w).2.external.length ≤
      match m with
      | .direct => directCap w.length
      | .buffered => w.length := by
  cases h : decode w with
  | none => rw [malformed m w h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h,encoded]
    cases m with
    | direct => simp only [observed,direct_count]; exact direct_bound _
    | buffered => simp only [observed,buffered_count]; exact once_cap _

theorem local_length (w : Word) :
    (execute .buffered w).2.internal.length ≤ directCap w.length := by
  cases h : decode w with
  | none => rw [malformed _ w h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h,encoded]
    simp only [observed,internal_eq,direct_count]
    exact direct_bound x

theorem local_exact (x : Source) :
    (execute .buffered (encode x)).2.internal =
      (execute .direct (encode x)).2.external := by
  rw [encoded,encoded]
  exact internal_eq _

theorem requests_iff (m : Mode) (w : Word) :
    (execute m w).2.external = [] ↔ decode w = none := by
  refine ⟨?_,fun h => by rw [malformed _ w h]⟩
  intro e
  cases h : decode w with
  | none => rfl
  | some x =>
    rw [(decode_iff ..).mp h,encoded] at e
    have z := congrArg List.length e
    have hp := x.players.property
    have hq := x.states.property
    have pos := Nat.mul_pos hq hp
    cases m <;> simp only [observed,direct_count,buffered_count,full,once,prefixOf,List.length_nil,Nat.mul_add,Nat.mul_one] at z <;> omega

end ATL.Encoding.Listed.Wire.Pull.Schedule
