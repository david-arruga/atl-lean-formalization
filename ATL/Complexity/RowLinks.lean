import ATL.Complexity.RowPrevious

/-! The three RowNavigation obligations parameterized by the physical
representation of a tape. The old 21-work-symbol interface is retained. -/
namespace ATL.Complexity.RowLinks
open Encoding RegionPass AtomSite RowLookup StackPush RegionTape DecisionLink LabelAddress
  FencedPrefix RowNavigation RowOffsets

variable {m n z : Nat} (M : Machine m z) (P : Machine n z)
  (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (b : Nat)
local notation "State" => Fin x.states.val
local notation "Stack" => List (Report x.states.val)

structure On (wrap : Tape 21 → Tape z) : Prop where
  last : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ i : State, i.val+1 = x.states.val →
    ∃ t ≤ b, Call M (RowLookup.first x (zero x)) (wrap (partialTape x j st [])) t true
      (RowLookup.first x i) (wrap (partialTape x j st []))
  prev : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ (i l : State), l.val+1 = i.val → ∀ w : Word, i.val+w.length = x.states.val →
    ∃ t ≤ b, Call P (address x i a) (wrap (partialTape x j st w)) t true
      (RowLookup.first x l) (wrap (partialTape x j st w))
  done : ∀ (st : Stack), st.length < x.formula.decode.nodeCount →
    ∀ w : Word, w.length = x.states.val →
    ∃ t ≤ b, Call P (address x (zero x) a) (wrap (partialTape x j st w)) t false
      (address x (zero x) a) (wrap (partialTape x j st w))


theorem original {M : Machine m 21} {P : Machine n 21} :
    On M P x j a b id ↔ Links M P x j a b :=
  ⟨fun h => ⟨h.last,h.prev,h.done⟩,fun h => ⟨h.last,h.prev,h.done⟩⟩

theorem good (st : Stack) (w : Word) : ∀ y ∈ partialStack w st, Good y := by
  intro y m
  rw [partialStack,List.mem_append] at m
  rcases m with e | e
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp e
    rfl
  · rcases List.mem_cons.mp e with rfl | r
    · rfl
    · exact stored st _ r

def cost (N : Nat) := 20*(N+2)^2

theorem bound (N : Nat) : 2*N+1 ≤ cost N ∧ RowPrevious.budget N ≤ cost N := by
  unfold cost RowPrevious.budget
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_left_comm N 4,
    Nat.mul_comm N 2,Nat.mul_comm N 7]
  omega

theorem indexed (h : Here x j a) :
    On RowEnds.last RowPrevious.machine x j a (cost (encodeGame x).length)
      (RowTrack.tape (marks x)) := by
  obtain ⟨l,r⟩ := bound (encodeGame x).length
  constructor
  · intro st _ i last
    obtain ⟨t,tb,c⟩ := RowEnds.reach x j a (partialStack [] st) h i last
    exact ⟨_,Nat.le_trans tb l,c⟩
  · intro st _ i y e w _
    obtain ⟨t,tb,c⟩ := RowPrevious.prev x j a (partialStack w st) h i y e
    exact ⟨_,by omega,c⟩
  · intro st _ w _
    obtain ⟨t,tb,c⟩ := RowPrevious.done x j a _ h (good x st w)
    exact ⟨_,Nat.le_trans tb r,c⟩

end ATL.Complexity.RowLinks
