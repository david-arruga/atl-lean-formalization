import ATL.Model.RelationMatrix

namespace ATL.RelationCheck
variable {q r p k : Nat}

open Model.Refinement

variable {Agent : Type} (G : Model Agent (Fin q) (Fin p))
  (H : Model Agent (Fin r) (Fin p)) (C : Agent → Prop)
  (X : Table q p) (Y : Table r p)

structure Represents : Prop where
  labels : ∀ s a, X.bit s a = true ↔ G.label s a
  menus : ∀ s, Faithful G C s (X.menu s)

theorem initial (a : Represents G C X) (b : Represents H C Y) (s t) :
    (start X Y s t).result = true ↔ atoms G H s t := by
  simp only [start,List.all_eq_true,List.mem_finRange,forall_const,beq_iff_eq,
    atoms,← a.labels,← b.labels]
  exact forall_congr' (fun i => by cases X.bit s i <;> cases Y.bit t i <;> simp)

theorem rounds (a : Represents G C X) (b : Represents H C Y) (back : Bool) (n : Nat) :
    ∀ s t, get (compute X Y back n) s t = true ↔
      round G H (· = C) (family C back) n s t := by
  induction n with
  | zero =>
    intro s t
    rw [get,compute,at_tabulate]
    exact initial G H C X Y a b s t
  | succ n ih =>
    intro s t
    let D := compute X Y back n
    let L := round G H (· = C) (family C back) n
    have f := correct G H C s t _ _ (a.menus s) (b.menus t) (get D) L ih
    have g := optional H G C t s _ _ (b.menus t) (a.menus s)
      (fun v u => get D u v) (fun v u => L u v) (fun v u => ih u v) back
    rw [get,compute,at_tabulate,update]
    simp only [Bool.and_eq_true,and_assoc]
    exact and_congr (ih s t) (and_congr f g)

theorem decide_simulation (a : Represents G C X) (b : Represents H C Y) (s t) :
    answer X Y false s t = true ↔ ∃ R, G.SimulationFor H (· = C) R ∧ R s t := by
  rw [answer,rounds G H C X Y a b]
  rw [show family C false = (fun _ => False) by funext D; simp [family]]
  exact oneWay _ _ _ _ _

theorem decide_bisimulation (a : Represents G C X) (b : Represents H C Y) (s t) :
    answer X Y true s t = true ↔ ∃ R, G.BisimulationFor H (· = C) R ∧ R s t := by
  rw [answer,rounds G H C X Y a b]
  rw [show family C true = (· = C) by funext D; simp [family]]
  exact twoWay _ _ _ _ _

end ATL.RelationCheck
