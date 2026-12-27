import ATL.Complexity.ATSCellPorts

/-! Every local query receives the same length budget. Padding to
that budget preserves every chosen menu position. Parsing a total
guess to a tuple is enough because all positions are checked. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed Listed.Certificate ATSPromise
variable {k p q : Nat}

theorem extendBits (xs : List Nat) (i : Fin xs.length) (r : Word) :
    Guess.value (bits xs ++ r) i.val = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons n xs ih =>
    rw [bits,List.append_assoc,List.cons_append]
    change Guess.value (ATSPrintIndex.unary n ++ false :: (bits xs ++ r)) i.val = _
    rw [Guess.block]
    obtain ⟨j,h⟩ := i
    cases j with
    | zero => rfl
    | succ j => exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem pad {r : Listed.Row k p q} {l : Nat} (a : Listed.choices r.menus ≤ l)
    (w : Fin k → Nat) (h : ∀ i, w i < (r.menus i).val) :
    ∃ z : Word, z.length = l ∧ Guess.positions k z = w := by
  have b : (bits (pack w)).length ≤ l := by
    rw [bits_length]
    exact Nat.le_trans (GameBounds.sum_mono _ _ _ h) a
  let u := List.replicate (l-(bits (pack w)).length) false
  refine ⟨bits (pack w) ++ u,by simp [u]; omega,?_⟩
  funext i
  have e := extendBits (pack w) ⟨i.val,by simp [pack]⟩ u
  simpa [pack,Guess.positions] using e

theorem room (s : Source) (i : Fin s.states.val) :
    Listed.choices (s.rows i).menus ≤ base (wire s) := by
  have := ATSQuery.row_budget s i
  unfold base wire
  omega

theorem invalid (w : Word) :
    (∃ z : Word, z.length = base w ∧ (¬ Parsed w ∨ fails w z)) ↔
      ¬ ATSSNSAT.Input.Legal w := by
  rw [illegal]
  constructor
  · rintro ⟨z,_,e|⟨s,d,i,b⟩⟩
    · exact .inl e
    · exact .inr ⟨s,d,fun h => Invalid.unsoundRow _ _ b (h i)⟩
  · rintro (e|⟨s,d,h⟩)
    · exact ⟨List.replicate _ false,List.length_replicate,.inl e⟩
    obtain ⟨i,a⟩ := Classical.not_forall.mp h
    obtain ⟨u,_,b⟩ := Invalid.witness _ a
    obtain ⟨z,l,g⟩ := pad (r:=s.rows i) (room s i) _ b.1
    have m : Invalid.bad (s.rows i) z := by
      unfold Invalid.bad
      simp only [g]
      exact b
    exact ⟨z,by rw [(Wire.decode_iff ..).mp d]; exact l,.inr ⟨s,d,i,m⟩⟩

def wins (r : Listed.Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) (z : Word) :=
  (verify r c u (Guess.positions k z)).out = true

theorem predecessor (s : Source) (ok : s.Valid) (i : Fin s.states.val)
    (c : Fin s.players.val → Bool) (u : Fin s.states.val → Bool) :
    (∃ z : Word, z.length = base (wire s) ∧ wins (s.rows i) c u z) ↔
      (s.system ok).toModel.cpre (fun a => c a = true) (fun t => u t = true) i := by
  rw [← correct s ok i c u]
  constructor
  · rintro ⟨z,_,b⟩; exact ⟨_,b⟩
  · rintro ⟨w,e⟩
    obtain ⟨z,l,g⟩ := pad (r:=s.rows i) (room s i) w ((accepted ..).mp e).1
    exact ⟨z,l,by rw [wins,g]; exact e⟩

end ATL.Complexity.ATSCell
