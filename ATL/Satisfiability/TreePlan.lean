import ATL.Satisfiability.TreeMerge

/-! A positional plan on pairs. At a nonempty waiting set the least
successful phase index strictly decreases for every direction. -/
namespace ATL.AlternatingTree
variable {L Q : Type} {d : Nat}

theorem first_nat {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ i, i < k ∧ P i
    · obtain ⟨i,u,v⟩ := b
      exact ih i u v
    · exact ⟨k,h,fun j a => Nat.le_of_not_gt (fun e => b ⟨j,e,a⟩)⟩

structure Plan (M : Machine L Q d) where
  live : Pair Q → Prop
  init : live M.init
  valid : ∀ p, live p → M.valid p
  rank : {p // live p} → Nat
  letter : {p // live p} → L
  rel : {p // live p} → Family Q d
  legal : ∀ x, M.legal x.val (letter x) (rel x)
  stay : ∀ x i, live (M.send x.val (rel x) i)
  lower : ∀ x i, ¬ x.val.clear → rank ⟨_,stay x i⟩ < rank x

variable {M : Machine L Q d}

theorem Machine.plan (win : M.Wins) : Nonempty (Plan M) := by
  obtain ⟨A,h,b⟩ := win
  let X := {p // A p}
  have least (x : X) := first_nat (h x.val x.property).2
  let r (x : X) := (least x).choose
  have act (x : X) : ∃ a R, M.legal x.val a R ∧
      ∀ i, ∃ t : A (M.send x.val R i), ¬ x.val.clear → r ⟨_,t⟩ < r x := by
    have g : M.phase A (r x) x.val := (least x).choose_spec.1
    cases e : r x with
    | zero =>
      rw [e,Machine.phase] at g
      obtain ⟨c,a,R,l,u⟩ := g
      exact ⟨a,R,l,fun i => ⟨u i,fun n => (n c).elim⟩⟩
    | succ k =>
      rw [e,Machine.phase] at g
      obtain ⟨a,R,l,u⟩ := g
      refine ⟨a,R,l,fun i => ⟨(u i).1,fun n => ?_⟩⟩
      exact Nat.lt_succ_of_le ((least ⟨_,(u i).1⟩).choose_spec.2 k ((u i).2.resolve_left n))
  exact ⟨⟨A,b,fun p a => (h p a).1,r,fun x => (act x).choose,
    fun x => (act x).choose_spec.choose,fun x => (act x).choose_spec.choose_spec.1,
    fun x i => ((act x).choose_spec.choose_spec.2 i).choose,
    fun x i => ((act x).choose_spec.choose_spec.2 i).choose_spec⟩⟩

namespace Plan
variable (P : Plan M)
abbrev Pos := {p // P.live p}

def advance (x : P.Pos) (i : Fin d) : P.Pos := ⟨_,P.stay x i⟩
def atWord : List (Fin d) → P.Pos
  | [] => ⟨_,P.init⟩
  | i :: w => P.advance (atWord w) i

def tree (w : List (Fin d)) := P.letter (P.atWord w)
abbrev Occ := {z : List (Fin d) × Q // (P.atWord z.1).val.active z.2}

theorem clause (x : P.Occ) :
    ∃ c ∈ M.transition x.val.2 (P.tree x.val.1),
      ∀ z ∈ c, P.rel (P.atWord x.val.1) x.val.2 z :=
  (P.legal _).1 _ x.property

noncomputable def run : Run M P.tree where
  Node := P.Occ
  root := ⟨([],M.start),rfl⟩
  addr x := x.val.1
  label x := x.val.2
  initial := ⟨rfl,rfl⟩
  valid x := (P.valid _ (P.atWord x.val.1).property).1 _ x.property
  pick x := (P.clause x).choose
  legal x := (P.clause x).choose_spec.1
  child x z h := ⟨(z.1 :: x.val.1,z.2),x.val.2,x.property,(P.clause x).choose_spec.2 _ h⟩
  follows _ _ _ := ⟨rfl,rfl⟩

noncomputable abbrev current (x : P.run.Node) := P.atWord (P.run.addr x)

theorem thread {x y : P.run.Node} (e : P.run.edge x y) :
    ∃ i, P.current y = P.advance (P.current x) i ∧
      P.rel (P.current x) (P.run.label x) (i,P.run.label y) := by
  obtain ⟨z,h,rfl⟩ := e
  exact ⟨z.1,rfl,(P.clause x).choose_spec.2 _ h⟩

theorem reset (u : Nat → P.run.Node) (edge : ∀ i, P.run.edge (u i) (u (i+1)))
    (k : Nat) : ∃ j, k ≤ j ∧ (P.current (u j)).val.clear := by
  induction e : P.rank (P.current (u k)) using Nat.strongRecOn generalizing k with
  | ind m ih =>
    by_cases b : (P.current (u k)).val.clear
    · exact ⟨k,Nat.le_refl _,b⟩
    obtain ⟨i,h,_⟩ := P.thread (edge k)
    have lt : P.rank (P.current (u (k+1))) < m := by
      rw [h,← e]
      exact P.lower _ i b
    obtain ⟨j,a,c⟩ := ih _ lt (k+1) rfl
    exact ⟨j,Nat.le_trans (Nat.le_succ _) a,c⟩

theorem buchi : P.run.Buchi := by
  intro u _ edge k
  apply Classical.byContradiction
  intro none
  obtain ⟨j,le,c⟩ := P.reset u edge k
  have propagate (t : Nat) (a : j ≤ t)
      (b : (P.current (u t)).val.track (P.run.label (u t))) :
      (P.current (u (t+1))).val.due (P.run.label (u (t+1))) := by
    obtain ⟨i,h,r⟩ := P.thread (edge t)
    rw [h]
    exact ⟨fun z => none ⟨t+1,by omega,z⟩,_,b,r⟩
  obtain ⟨m,w,g⟩ := P.reset u edge (j+1)
  apply g (P.run.label (u m))
  clear g
  induction w with
  | refl => exact propagate j (Nat.le_refl _) (.inr ⟨c,(show P.Occ from u j).property⟩)
  | step a ih => exact propagate _ (Nat.le_trans (Nat.le_succ j) a) (.inl ih)

end Plan

theorem Machine.nonempty_iff : (∃ V, M.Accepts V) ↔ M.Wins := by
  constructor
  · rintro ⟨V,r,b⟩
    exact r.wins b
  · intro h
    obtain ⟨P⟩ := Machine.plan h
    exact ⟨P.tree,P.run,P.buchi⟩

end ATL.AlternatingTree
