import ATL.Encoding.RelationInitial
import ATL.Encoding.RelationVMSource

namespace ATL.Encoding.Listed.Relation.VM.Initial
open Forward Validation RelationCheck

def bits (z : Instance) := startBits (left z) (right z)

theorem head (z : Instance) (back : Bool) :
    ∃ tail, code z back = bits z ++ tail := by
  let X := left z
  let Y := right z
  have g (n : Nat) : ∃ t, rounds X Y back n = bits z ++ t := by
    induction n with
    | zero => exact ⟨[],(List.append_nil _).symm⟩
    | succ n ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨t ++ cycleBits X Y back,by rw [rounds,h,List.append_assoc]⟩
  obtain ⟨t,h⟩ := g (z.left.states.val*z.states.val)
  refine ⟨t ++ (false::putHeader (addr (z.left.start,z.point)) []),?_⟩
  change program X Y back z.left.start z.point = _
  rw [program,h,List.append_assoc]

theorem clock (z : Instance) :
    2*(bits z).length ≤ elapsed z ∧ elapsed z ≤ 4*(bits z).length := by
  have g := Seed.clock (left z) (right z) z.left.states.property z.states.property z.left.atoms.property
  unfold elapsed bits
  omega

theorem terminal (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧
      let S := (machine K).run t (start K w)
      stopped S ∧
      (∀ j, j < t → stopped ((machine K).run j (start K w)) = false) ∧
      (∀ b, S = .reject ↔ (limited K w b).1 = none) ∧
      (∀ l r m s, S = .write l r m s ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z ∧
          l = keep (Prepare.prepared (source (lhs z))) ∧
          r = keep (Prepare.prepared (source (rhs z))) ∧
          m = Physical.place z.mask.toList.reverse ∧ s = ready z ∧
          s.tapes.out = Physical.place (bits z).reverse ∧
          ∀ back, ∃ tail, code z back = bits z ++ tail) := by
  obtain ⟨t,a,h⟩ := first K w
  refine ⟨t,a,?_⟩
  rw [h.eq]
  refine ⟨h.stop,h.live,fun b => ?_,fun l r m s => ?_⟩
  · rw [← noAnswer,target]
    cases permitted K w <;> simp [answer]
  · constructor
    · unfold target
      cases e : permitted K w with
      | none => intro g; contradiction
      | some z =>
        obtain ⟨eq,hk,ok⟩ := (permitted_iff ..).mp e
        intro g
        cases g
        exact ⟨z,eq,hk,ok,rfl,rfl,rfl,rfl,by simp [ready,Seed.result,bits]; rfl,head z⟩
    · rintro ⟨z,eq,hk,ok,rfl,rfl,rfl,rfl,_⟩
      rw [target,(permitted_iff K w z).mpr ⟨eq,hk,ok⟩]
      rfl

end ATL.Encoding.Listed.Relation.VM.Initial
