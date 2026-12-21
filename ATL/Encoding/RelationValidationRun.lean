import ATL.Encoding.RelationChannels

namespace ATL.Encoding.Listed.Relation.Validation

def price (K B : Nat) := readCost K B + splitCost B + (work K B+1) + (work K B+1)

theorem price_eq (K B : Nat) : price K B = 2*K+61*B+17+768*B^(K+3) := by
  unfold price readCost splitCost work
  omega

def permitted (K : Nat) (w : Word) : Option Instance :=
  (decode w).filter fun z =>
    decide (z.left.players.val ≤ K) && accepted (lhs z) && accepted (rhs z)

theorem permitted_iff (K : Nat) (w : Word) (z : Instance) :
    permitted K w = some z ↔ w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z := by
  simp [permitted,Option.filter_eq_some_iff,decoded,accepted_iff,legal,and_assoc]

def finish (K : Nat) (w : Word) : State K :=
  match permitted K w with
  | none => .reject
  | some z => success z

theorem done (K : Nat) (w : Word) : stopped (finish K w) := by
  unfold finish
  cases permitted K w <;> rfl

theorem compiled (K : Nat) (w : Word) :
    Within (price K w.length) (start K w) (finish K w) := by
  have a := readRun K w
  unfold finish permitted
  cases e : Reader.read K w with
  | none =>
    have bad : ((decode w).filter fun z =>
        decide (z.left.players.val ≤ K) && accepted (lhs z) && accepted (rhs z)) = none := by
      change permitted K w = none
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro z h
      obtain ⟨eq,hk,_⟩ := (permitted_iff ..).mp h
      exact Nat.not_le_of_lt ((Reader.read_none ..).mp e z eq) hk
    rw [bad]
    rw [e] at a
    exact a.more (by unfold price; omega)
  | some l =>
    obtain ⟨z,rfl,hk,rfl⟩ := (Reader.read_iff ..).mp e
    rw [e] at a
    have j := (a.join (splitting z)).join (leftRun z hk)
    rw [(decoded _ z).mpr rfl]
    cases h : accepted (lhs z) with
    | false =>
      rw [h,if_neg (by decide)] at j
      simp only [Option.filter,h,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false]
      exact j.more (by unfold price; omega)
    | true =>
      rw [h,if_pos rfl] at j
      have g := j.join (rightRun z hk)
      cases h' : accepted (rhs z) <;>
        simp only [Option.filter,h,h',decide_eq_true hk,Bool.true_and,Bool.false_eq_true,
          if_true,if_false] at g ⊢ <;> exact g

theorem first (K : Nat) (w : Word) :
    ∃ t, t ≤ price K w.length ∧ run t (start K w) = finish K w ∧
      ∀ j, j < t → stopped (run j (start K w)) = false := by
  suffices ∀ N, Within N (start K w) (finish K w) →
      ∃ t, t ≤ N ∧ run t (start K w) = finish K w ∧
        ∀ j, j < t → stopped (run j (start K w)) = false from this _ (compiled ..)
  intro N h
  induction N with
  | zero =>
    obtain ⟨i,a,b⟩ := h
    exact ⟨i,a,b,by intro j e; omega⟩
  | succ N ih =>
    by_cases prior : Within N (start K w) (finish K w)
    · obtain ⟨t,a,b,c⟩ := ih prior
      exact ⟨t,by omega,b,c⟩
    obtain ⟨i,a,b⟩ := h
    refine ⟨i,a,b,?_⟩
    intro j lt
    cases e : stopped (run j (start K w)) with
    | false => rfl
    | true =>
      apply False.elim
      apply prior
      refine ⟨j,by omega,?_⟩
      rw [← fixed _ e (i-j),← plus,Nat.add_sub_of_le (Nat.le_of_lt lt),b]

theorem deadline (K : Nat) (w : Word) : run (price K w.length) (start K w) = finish K w := by
  obtain ⟨t,h,g⟩ := compiled K w
  rw [← Nat.add_sub_of_le h,plus,g,fixed _ (done K w)]

end ATL.Encoding.Listed.Relation.Validation
