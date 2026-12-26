import ATL.Encoding.GuardedRenumber

/-! Composition through renumbered rows. Charge an additional q+1
per row and k+1 per access to absorb positional lookups in the two
lists returned by normalization. The final physical clock still
starts at the explicit word. -/
namespace ATL.Encoding.Guarded.Compression
open Listed.Forward

theorem through_eq {A P S T : Type} {M N : Model A S P} {L : Model A T P}
    {R : S → T → Prop} (h : M.AlternatingBisimulation N Eq)
    (g : N.AlternatingBisimulation L R) : M.AlternatingBisimulation L R := by
  constructor
  · intro s t e p
    exact (h.atoms (s := s) rfl p).trans (g.atoms e p)
  · intro s t e C m
    obtain ⟨n,f⟩ := h.forth (s := s) rfl C m
    obtain ⟨l,u⟩ := g.forth e C n
    refine ⟨l,fun w hw => ?_⟩
    obtain ⟨v,hv,r⟩ := u w hw
    obtain ⟨z,hz,rfl⟩ := f v hv
    exact ⟨z,hz,r⟩
  · intro t s e C m
    obtain ⟨n,f⟩ := g.back e C m
    obtain ⟨l,u⟩ := h.back (s := s) rfl C n
    refine ⟨l,fun w hw => ?_⟩
    obtain ⟨v,hv,rfl⟩ := u w hw
    exact f w hv

variable (x : Input)

def allowance := 420*(budget x+1)^4
def front := (normalize x).cost + (budget x+1)*(normalize x).out.write.cost

theorem clock :
    front x + (normalize x).out.second ≤ 2^(6*allowance x+budget x+15) := by
  have t : x.players.val + x.atoms.val + (normalize x).cost ≤ allowance x := normalize_cost x
  have u := Nat.le_trans (charges x) t
  have h := Input.product (Input.inc (Nat.le_refl (budget x))) (normalize x).out.total
  rw [Nat.mul_add] at h
  have z := Nat.le_mul_of_pos_left (normalize x).out.second (Nat.succ_pos (budget x))
  rw [front,Nat.add_assoc]
  apply Input.combine
  · exact Input.widen (Nat.le_of_lt Nat.lt_two_pow_self) (by omega)
  · exact Input.widen (Nat.le_trans (Nat.add_le_add_left z _) h) (by omega)

theorem explicit :
    let y := (normalize x).out
    front x ≤ 2^(6*allowance x+budget x+15) ∧
    Bare.readGame y.write.out = some (y.explicit,[]) ∧
    (Bare.attach y.explicit).game.transitionCount ≤ 2^Boundary.implicitSize x ∧
    x.model.AlternatingBisimulation (Bare.attach y.explicit).game.toModel Eq := by
  intro y
  refine ⟨Nat.le_trans (Nat.le_add_right ..) (clock x),y.read_back,?_,same_states x⟩
  rw [show y.explicit = compact x from output x]
  exact table_count x

theorem toATS :
    let y := (normalize x).out
    let d := Bare.table y.explicit
    let a := Gate.source y.write.out
    let t := y.second
    front x + t ≤ 2^(6*allowance x+budget x+15) ∧
    Gate.answer (Gate.run Gate.reader t a) = some true ∧
    (∀ n, n < t → Gate.answer (Gate.run Gate.reader n a) = none) ∧
    (Gate.run Gate.reader t a).back.work.input = Physical.place (Bare.encode d) ∧
    Bare.read (Bare.encode d) = some (d,[]) ∧
    ∃ (ok : (Bare.expand d).Valid), ∃ R,
      x.model.AlternatingBisimulation ((Bare.expand d).system ok).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start d.start := by
  intro y d a t
  obtain ⟨_,v,w,e,b,ok,R,f,g,h,i⟩ := y.toATS
  exact ⟨clock x,v,w,e,b,ok,R,through_eq (same_states x) f,g,h,i⟩

end ATL.Encoding.Guarded.Compression
