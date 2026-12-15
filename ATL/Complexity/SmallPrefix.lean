import ATL.Complexity.SmallRows

/-! A decision tape through every row of a game with at most two
states. The formula suffix remains completely unrestricted. -/
namespace ATL.Complexity.SmallPrefix
open Encoding Block Skip DecisionSeq TapeReader

def parse (w : Word) : Option Word := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  SmallRows.parse k.val p.val b

abbrev machine := follow (HeaderSequence.machine 3 2) SmallRows.machine

theorem on_headers (k p : Positive) (w : Word) :
    parse (positive.bits k ++ (positive.bits p ++ w)) = SmallRows.parse k.val p.val w := by
  simp [parse,roundTrip]

theorem bad {w : Word} (h : HeaderSequence.read 2 w = none) : parse w = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r e
  change parse w = some r at e
  simp only [parse,bind,Option.bind_eq_some_iff] at e
  obtain ⟨x,a,y,b,_⟩ := e
  simp [HeaderSequence.read,a,b] at h

theorem reads (w : Word) : Reads machine w 0 (parse w) (33*(w.length+4)^2) := by
  have bound : w.length+1+(4+SmallRows.budget w.length) ≤ 33*(w.length+4)^2 := by
    simp only [SmallRows.budget,Nat.pow_two,Nat.mul_add,Nat.add_mul]
    omega
  cases h : HeaderSequence.read 2 w with
  | none =>
    rw [bad h]
    obtain ⟨t,_,le,p⟩ := HeaderSequence.failure (InputCursor.start 3 w) h
    exact ⟨t,by omega,_,_,fail _ p⟩
  | some r =>
    obtain ⟨le,_,p⟩ := HeaderSequence.success (InputCursor.start 3 w) h
    simp only [HeaderSequence.read,bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨⟨k,a⟩,x,⟨z,b⟩,y,e⟩ := h
    dsimp only at y e
    subst b
    have eq := (positive.exactRead ..).mp x
    rw [(positive.exactRead ..).mp y] at eq
    have g : Reads (HeaderSequence.machine 3 2) w 0 (some r) (w.length+1) := by
      rw [Int.zero_add] at p
      refine ⟨?_,by omega,_,by omega,p⟩
      rw [eq,← List.append_assoc,List.length_append,Nat.add_sub_cancel,List.drop_left]
    have tail : Reads SmallRows.machine w (w.length-r.length) (SmallRows.parse k.val z.val r)
        (4+SmallRows.budget w.length) := by
      rw [eq,← List.append_assoc,List.length_append,Nat.add_sub_cancel]
      simpa only [List.append_nil,List.length_append] using SmallRows.spec k z [] r
    rw [show parse w = SmallRows.parse k.val z.val r by rw [eq,on_headers]]
    exact mono (chain (f := SmallRows.parse k.val z.val) g (by intro s es; cases es; exact tail))
      bound

theorem complete (w : Word) :
    ∃ t ≤ 33*(w.length+4)^2, machine.FirstHalt w t (parse w).isSome ∧
      ∀ r, parse w = some r →
        (machine.run w t).head + (r.length : Int) = w.length ∧
        (machine.run w t).tape = Machine.initialTape w :=
  first_halt (reads w)

end ATL.Complexity.SmallPrefix
