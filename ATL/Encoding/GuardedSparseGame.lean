import ATL.Encoding.GuardedSparseRow

/-! Compile all locations, charging the lengths and the tests
separately. Row and menu lists in the result are accessed by
position. The composite clock below pays for these traversals. -/
namespace ATL.Encoding.Guarded.Sparse
variable (x : Source)

def build := batch fun s => package (x.rows s)

theorem build_length : (build x).out.length = x.states.val := by
  rw [build,batch_out,List.length_map,List.length_finRange]

def number : Bill Input :=
  let t := build x
  ⟨⟨x.players,x.atoms,x.states,x.start,FromATS.readRows t.out (build_length x)⟩,t.cost + 5⟩

theorem at_state (s : Fin x.states.val) :
    (number x).out.rows s = numbered (x.rows s) := by
  have h := batch_get (fun i => package (x.rows i)) s
  rw [List.getElem?_eq_getElem (by rw [batch_out,List.length_map,List.length_finRange]; exact s.isLt)] at h
  exact (congrArg FromATS.Entry.read (Option.some.inj h)).trans (package_read _)

theorem bisimulation :
    (model x.rows).AlternatingBisimulation (number x).out.model Eq := by
  have h : (fun s : Fin x.states.val => ((number x).out.rows s).expand) =
      fun s => (numbered (x.rows s)).expand :=
    funext fun s => congrArg Row.expand (at_state x s)
  exact Eq.mpr (congrArg (fun rs : Fin x.states.val → GameRow x.players.val x.atoms.val x.states.val =>
    (model x.rows).AlternatingBisimulation (game x.players.property rs).toModel Eq) h)
      (identity x.players.property x.rows)

theorem dense_size : (number x).out.units ≤ 4*units x := by
  have h := sum_affine (fun i : Fin x.states.val => ToExplicit.mass ((number x).out.rows i))
    (fun i => rowSize (x.rows i)) 4 0 (by
      intro i
      rw [at_state,Nat.add_zero]
      exact numbered_size _)
  change x.players.val + x.atoms.val + x.states.val +
    sum (fun s : Fin x.states.val => ToExplicit.mass ((number x).out.rows s)) ≤ _
  unfold units
  omega

theorem dimensions : x.players.val + x.atoms.val + x.states.val ≤ units x := Nat.le_add_right ..

theorem number_cost : (number x).cost ≤ 50*(units x+1)^2 := by
  have t := sum_affine (fun s => (package (x.rows s)).cost) (fun s => rowSize (x.rows s))
    (10*units x+33) 0 (by
      intro s
      rw [Nat.add_zero]
      apply package_cost
      have h := local_le (fun i => rowSize (x.rows i)) s
      exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans h (Nat.le_add_left ..)))
  have l := dimensions x
  have b : sum (fun i => rowSize (x.rows i)) ≤ units x := Nat.le_add_left ..
  have g := Nat.mul_le_mul_left (10*units x+33) b
  simp only [number,build,batch_cost,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.one_mul,Nat.mul_one,Nat.zero_mul] at *
  omega

/-- On the list representation a new state or menu access may take as
many steps as there are rows or players, both at most units. -/
def front := (number x).cost + (units x+1)*(number x).out.write.cost

theorem front_clock : front x ≤ 2^(17*units x+11) := by
  have d := dense_size x
  have n : (number x).cost ≤ 2^(17*units x+10) := by
    have s := Nat.pow_le_pow_left (Input.inc (Nat.le_refl (units x))) 2
    rw [← Nat.pow_mul] at s
    exact Nat.le_trans (number_cost x)
      (Input.widen (Input.product (by decide : 50 ≤ 2^6) s) (by omega))
  exact Input.combine n (Input.widen (Input.product (Input.inc (Nat.le_refl (units x)))
    (number x).out.write_cost) (by omega))

theorem explicit :
    let y := (number x).out
    front x ≤ 2^(17*units x+11) ∧
    Listed.Forward.Bare.readGame y.write.out = some (y.explicit,[]) ∧
    (model x.rows).AlternatingBisimulation y.model Eq ∧ y.start = x.start :=
  ⟨front_clock x,(number x).out.read_back,bisimulation x,rfl⟩

end ATL.Encoding.Guarded.Sparse
