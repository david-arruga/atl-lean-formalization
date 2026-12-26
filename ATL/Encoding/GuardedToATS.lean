import ATL.Encoding.GuardedBudget

/-! REP-005(5). The first stage emits a query-free bit string. The
second stage starts from exactly that string. It emits an ATS with
shared rows and an explicit reference per output state. The sum keeps
the indexed front end and the physical back end separately visible. -/
namespace ATL.Encoding.Guarded.Input
open Listed.Forward ToExplicit
variable (x : Input)

theorem write_length : x.write.out.length ≤ x.write.cost := by
  let f := fun i => wireRow (x.rows i)
  have h (i : Fin x.states.val) : (f i).out.length ≤ (f i).cost := by
    have := Nat.le_mul_of_pos_left ((f i).out.length+1)
      (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 16*(x.states.val+1))
    change _ ≤ (materialize (x.rows i)).cost + 16*(x.states.val+1)*((f i).out.length+1)
    omega
  have b : x.prefixBits.length+1 ≤ 16*(x.states.val+1)*(x.prefixBits.length+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have g := GameBounds.sum_mono (List.finRange x.states.val)
    (fun i => (f i).out.length) (fun i => (f i).cost) h
  change (x.prefixBits ++ (batch f).out.flatten).length ≤
    (batch f).cost + 16*(x.states.val+1)*(x.prefixBits.length+1)
  simp only [List.length_append,batch_out,batch_cost,List.length_flatten,List.map_map,
    Function.comp_def,sum]
  omega

def second := Gate.time (Bare.attach x.explicit)

theorem second_le : x.second ≤ 2^(6*x.units+13) := by
  have h : x.players.val+x.atoms.val+x.states.val ≤ 2^(2*x.units) := by
    apply Nat.le_trans _ (Nat.le_of_lt Nat.lt_two_pow_self)
    unfold units
    omega
  have s := combine h x.transitions
  have v := Nat.pow_le_pow_left s 3
  rw [← Nat.pow_mul] at v
  exact Nat.le_trans (Bare.comparison x.explicit).2.2.2.2.1
    (widen (product (by decide : 831 ≤ 2^10) v) (by omega))

theorem total : x.write.cost + x.second ≤ 2^(6*x.units+14) :=
  combine (widen x.write_cost (by omega)) x.second_le

theorem toATS :
    let d := Bare.table x.explicit
    let a := Gate.source x.write.out
    let t := x.second
    x.write.cost + t ≤ 2^(6*x.units+14) ∧
    Gate.answer (Gate.run Gate.reader t a) = some true ∧
    (∀ n, n < t → Gate.answer (Gate.run Gate.reader n a) = none) ∧
    (Gate.run Gate.reader t a).back.work.input = Physical.place (Bare.encode d) ∧
    Bare.read (Bare.encode d) = some (d,[]) ∧
    ∃ (ok : (Bare.expand d).Valid), ∃ R,
      x.model.AlternatingBisimulation ((Bare.expand d).system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start d.start := by
  intro d a t
  have h := Bare.comparison x.explicit
  have eq : a = Gate.source (Bare.bits x.explicit) := congrArg Gate.source x.write_eq
  rw [eq]
  exact ⟨x.total,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

end ATL.Encoding.Guarded.Input
