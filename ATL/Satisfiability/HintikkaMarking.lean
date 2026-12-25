import ATL.Satisfiability.HintikkaMinimality

/-! Inspect the initial graph, marking and the beta choice in GS09
Corollary 5.7 separately. This check is independent of the existence
of a realization tree as defined in HintikkaRealization. -/
namespace ATL.Hintikka.Minimality
open Form Tableau

theorem concrete_order : ∃ o : Order node, o.pos = [(empty,seed),(all,u)] ∧ o.negs = [] := by
  refine ⟨⟨[(empty,seed),(all,u)],[],?_,by simp,?_,?_⟩,rfl,rfl⟩
  · simp [seed,u]
  · rintro ⟨C,f⟩
    simp [node,seed,body,loop,u,delay,x,conj,a]
  · rintro ⟨C,f⟩
    simp [node,seed,body,loop,u,delay,x,conj,a]

theorem consistent_node : consistent node :=
  fun f h g => (of_model one).consistent () f ((actual true).2 _ h) ((actual true).2 _ g)

theorem self_loop (o : Order node) (p : Bool) (v : o.Profile) :
    SR p (o.prestate p v) node := by
  have pair := successors o p v
  have m : Minimal (o.prestate p v) node :=
    ⟨pair.2,node_closed,fun _ e d _ => forced d (e _ pair.1)⟩
  have h : HasNext node := ⟨empty,seed,.inl (.inr (.inl rfl))⟩
  exact ⟨node,m,funext fun f => propext ⟨Or.inl,
    fun k => k.elim id fun z => (z.1 h).elim⟩⟩

theorem graph (p : Bool) :
    (∀ D, Generated seed p D ↔ D = node) ∧ consistent node ∧
    ∀ (o : Order node) (v : o.Profile) D, SR p (o.prestate p v) D ↔ D = node := by
  refine ⟨fun D => ⟨only_node,by rintro rfl; exact (actual p).1⟩,consistent_node,?_⟩
  intro o v D
  exact ⟨unique (successors o _ v).1 (successors o _ v).2,by rintro rfl; exact self_loop o p v⟩

/-- On the unique vertex, even the marking test without an explicit
guard or eventuality premise cannot start. -/
def marked (o : Order node) (p : Bool) : Nat → Prop
  | 0 => node b
  | k+1 => marked o p k ∨ ∃ i : o.Low, o.pos.get i = (all,u) ∧
      ∀ v : o.Profile, o.fires v i → SR p (o.prestate p v) node ∧ marked o p k

theorem unmarked (o : Order node) (p : Bool) (k : Nat) : ¬ marked o p k := by
  induction k with
  | zero => exact absent
  | succ k ih =>
    rw [marked]
    rintro (h|⟨i,_,h⟩)
    · exact ih h
    · let v : o.Profile := fun _ => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩
      exact ih (h v (fun _ _ => rfl)).2

def enlarged (f : T) := node f ∨ f = b

theorem enlarged_closed : Closed enlarged := by
  constructor <;> simp only [enlarged,node,seed,loop,body,delay,conj,u,x,a,b] <;> grind

theorem beta_conflict (o : Order node) (p : Bool) (v : o.Profile) :
    Sub (o.prestate p v) enlarged ∧ Closed enlarged ∧ Sub enlarged (extended one ()) ∧
    enlarged b ∧ ¬ Minimal (o.prestate p v) enlarged ∧
    ∀ D, SR p (o.prestate p v) D → ¬ D b := by
  have pair := successors o p v
  refine ⟨fun f h => .inl (pair.2 f h),enlarged_closed,?_,.inr rfl,?_,?_⟩
  · rintro f (h|rfl)
    · exact (actual p).2 _ h
    · exact trivial
  · intro m
    exact absent (m.least node pair.2 node_closed (fun _ t => .inl t) _ (.inr rfl))
  · intro D h
    rw [unique pair.1 pair.2 h]
    exact absent

end ATL.Hintikka.Minimality
