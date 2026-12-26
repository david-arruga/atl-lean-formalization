import ATL.Encoding.GuardedLinear
import ATL.Encoding.GuardedTranslation
import ATL.Encoding.ListedProjectExpandUniform

/-! REP-005(5). Write a query-free explicit game and start the full
physical writer on that word. Its clock includes the dictionary stage,
the bank exchange and the expansion to literal rows. The final cells
represent a reduced frame, with one listed row per output location.
The front-end charge is for indexed words. -/
namespace ATL.Encoding.Guarded.Compression
open Listed Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand

variable (x : Input)

/-- Absorb the k coordinates per explicit table entry used to price
the physical writer. These are bounds on work, with no extra input. -/
theorem literalCoordinates : Full.coordinates x.explicit ≤ 2^(3*x.units+1) := by
  let m := (Bare.attach x.explicit).game.transitionCount
  have b : x.players.val+x.atoms.val+x.states.val ≤ x.units := by
    unfold Input.units
    omega
  have h := Input.product (Input.inc x.dimensions.1) x.transitions
  have h' : (x.players.val+1)*m ≤ 2^(3*x.units) := Input.widen h (by omega)
  have s : x.players.val+x.atoms.val+x.states.val ≤ 2^(3*x.units) :=
    Input.widen (Nat.le_trans b (Nat.le_of_lt Nat.lt_two_pow_self)) (by omega)
  change x.players.val+x.atoms.val+x.states.val+m+x.players.val*m ≤ _
  rw [Nat.add_assoc,Nat.add_comm m,← Nat.succ_mul]
  exact Input.combine s h'

theorem literalDuration : Full.duration x.explicit ≤ 2^(9*x.units+14) := by
  have p := Nat.pow_le_pow_left (literalCoordinates x) 3
  rw [← Nat.pow_mul] at p
  exact Nat.le_trans (Full.uniform x.explicit)
    (Input.widen (Input.product (by decide : 1232 ≤ 2^11) p) (by omega))

theorem literalDirect :
    let z := Bare.expand (Bare.table x.explicit)
    let f := prefixOf z
    let a := Full.start x.write.out
    let t := Full.duration x.explicit
    x.write.cost + t ≤ 2^(9*x.units+15) ∧
    Full.halt (Full.execute t a) = true ∧
    (∀ n, n < t → Full.halt (Full.execute n a) = false) ∧
    (Full.execute t a).back.work.input = Physical.place (frame.bits f).reverse ∧
    (∀ i : Nat, (Full.execute t a).back.work.input.cells ((i : Int)+1) = (frame.bits f)[i]?) ∧
    (frame.run (frame.bits f)).1 = some (f,[]) ∧
    Sets.Reduced z ∧
    ∃ (ok : z.Valid), ∃ R,
      x.model.AlternatingBisimulation (z.system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start f.start := by
  intro z f a t
  have eq : a = Full.start (Bare.bits x.explicit) := congrArg Full.start x.write_eq
  rw [eq]
  have h := Full.comparison x.explicit x.players.val x.atoms.val (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨Input.combine (Input.widen x.write_cost (by omega)) (literalDuration x),
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩

theorem literalClock : front x + Full.duration (normalize x).out.explicit ≤
    2^(9*allowance x+budget x+16) := by
  have u : (normalize x).out.units ≤ allowance x :=
    Nat.le_trans (charges x) (normalize_cost x)
  exact Input.combine
    (Input.widen (explicit x).1 (by omega))
    (Input.widen (literalDuration (normalize x).out) (by omega))

theorem literal :
    let y := (normalize x).out
    let z := Bare.expand (Bare.table y.explicit)
    let f := prefixOf z
    let a := Full.start y.write.out
    let t := Full.duration y.explicit
    front x + t ≤ 2^(4*budget x+24) ∧
    Full.halt (Full.execute t a) = true ∧
    (∀ n, n < t → Full.halt (Full.execute n a) = false) ∧
    (Full.execute t a).back.work.input = Physical.place (frame.bits f).reverse ∧
    (∀ i : Nat, (Full.execute t a).back.work.input.cells ((i : Int)+1) = (frame.bits f)[i]?) ∧
    (frame.run (frame.bits f)).1 = some (f,[]) ∧
    Sets.Reduced z ∧
    ∃ (ok : z.Valid), ∃ R,
      x.model.AlternatingBisimulation (z.system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start f.start := by
  intro y z f a t
  obtain ⟨_,h,n,e,c,b,r,ok,R,v,w,u,i⟩ := literalDirect y
  exact ⟨literalLinear x,h,n,e,c,b,r,ok,R,through_eq (same_states x) v,w,u,i⟩

end ATL.Encoding.Guarded.Compression
