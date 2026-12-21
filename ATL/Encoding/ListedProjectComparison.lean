import ATL.Encoding.ListedProjectAnswer

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

/-- Promote the paid polynomial factors to a single exponential. -/
theorem power (x : Source) (ok : x.Valid) :
    Reader.time x ≤ 2^(7*units x+18) := by
  let B := units x
  have a : B+1 ≤ 2^B := Nat.lt_two_pow_self
  have b : B+8 ≤ 2^(B+3) := by rw [Nat.pow_add]; omega
  have c : radius B ≤ 2^B * 2^(B+3) := Nat.mul_le_mul a b
  have d : 2^x.memberships ≤ 2^B :=
    Nat.pow_le_pow_right (by decide) (by unfold B units; omega)
  apply Nat.le_trans (onLists x ok)
  apply Nat.le_trans (Nat.mul_le_mul (show 384 ≤ 2^9 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul d c) c) c))
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold B; omega)

theorem reduced (x : Source) (ok : x.Valid) (h : Sets.Reduced x) :
    Reader.time x ≤ 2^(7*(Sets.size x+x.atoms.val)+18) := by
  rw [Sets.size,Sets.count_eq x h]
  exact power x ok

theorem outputCell (w : Word) (i : Nat) :
    Physical.cells w.reverse ((i : Int)+1) = w[i]? := by
  induction w using ATL.Complexity.IndexOrder.snoc_induction with
  | nil => simp [Physical.cells]
  | append_singleton w b ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,Physical.cells,
      List.length_reverse]
    by_cases h : i = w.length
    · subst i
      simp
    · rw [if_neg (by omega),ih]
      by_cases lt : i < w.length
      · exact (List.getElem?_append_left lt).symm
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

/-- A proof-only query supplies the existing semantic structures.
Neither the source frame nor the explicit CGS carries this query. -/
def attach (f : Frame) : Source :=
  ⟨f.players,f.atoms,f.states,f.start,f.rows,.atom ⟨0,f.atoms.property⟩⟩

theorem comparison (f : Frame) (ok : (attach f).Valid) (h : Sets.Reduced (attach f)) :
    let x := attach f
    let a := Reader.start (frame.bits f)
    let t := Reader.time x
    let y := Bare.projectGame x.target
    Reader.halt (Reader.run t a) = true ∧
    (∀ n, n < t → Reader.halt (Reader.run n a) = false) ∧
    (Reader.run t a).body.tapes.result = Physical.place (Bare.bits y).reverse ∧
    (∀ i : Nat, (Reader.run t a).body.tapes.result.cells ((i : Int)+1) = (Bare.bits y)[i]?) ∧
    Bare.readGame (Bare.bits y) = some (y,[]) ∧
    t ≤ 2^(7*(Sets.size x+f.atoms.val)+18) ∧
    ∃ R, (x.system ok).toModel.AlternatingBisimulation (Bare.attach y).game.toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R f.start y.start := by
  intro x a t y
  obtain ⟨s,e,g⟩ := Reader.first x ok
  refine ⟨s,e,g,?_,(Bare.readGame_iff ..).mpr (List.append_nil _).symm,reduced x ok h,
    Eq,x.covers ok,fun s => ⟨s,rfl⟩,fun s => ⟨s,rfl⟩,rfl⟩
  intro i
  change (Reader.run (Reader.time x) (Reader.start (source x))).body.tapes.result.cells _ = _
  rw [g]
  exact outputCell _ _

end ATL.Encoding.Listed.Wire.Pull.Project.Model
