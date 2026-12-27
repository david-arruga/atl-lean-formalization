import ATL.Complexity.ATSRetainedBank

/-! Independent producers may run in parallel. Each is a single fixed
machine, and the number of components is fixed before the input. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSOracleTape.Setup
variable {Q K R J I L : Type} {s k j : Nat}

theorem stopped (P : Program Q K Bool) {x y : State Q K Bool} {t u : Nat}
    (path : P.Path x t y) (ok : P.answer y.control = some true) (le : t ≤ u) :
    P.runFrom x u = y := by
  obtain ⟨i,l,r⟩ := path
  have b := Nat.le_trans l le
  clear le
  induction b with
  | refl => exact r
  | step _ ih => rw [Program.runFrom,ih,Program.tick,ok]

theorem pairRun (P : Program Q K Bool) (D : Program R J Bool)
    (a : K → Option Axis) (b : J → Option Axis) (w : Word) (p z H t : Nat) :
    (P.together D).runFrom (entry (P.together D) id (Sum.elim a b) w p z H) t =
      Program.paired (P.runFrom (entry P id a w p z H) t)
        (D.runFrom (entry D id b w p z H) t) := by
  induction t with
  | zero =>
    simp only [Program.runFrom,entry,Program.enter,Program.paired,Program.together]
    congr 1
    funext i
    cases i <;> rfl
  | succ t ih => rw [Program.runFrom,ih,Program.together_tick]; rfl

theorem Generates.pair {x : Word → Stacks I Bool} {y : Word → Stacks L Bool}
    (h : Generates s k j x) (g : Generates s k j y) :
    Generates s k j (fun w => Sum.elim (x w) (y w)) := by
  obtain ⟨Q,K,lq,lk,P,a,r,d,f⟩ := h
  obtain ⟨R,J,lr,lj,D,b,u,e,v⟩ := g
  let ports : I ⊕ L → Option (K ⊕ J) :=
    Sum.elim (fun i => (r i).map .inl) (fun i => (u i).map .inr)
  refine ⟨Q × R,K ⊕ J,inferInstance,inferInstance,P.together D,Sum.elim a b,ports,
    max d e,fun w => ?_⟩
  obtain ⟨m,pm,okm,em⟩ := f w
  obtain ⟨n,pn,okn,en⟩ := v w
  refine ⟨Program.paired m n,⟨_,Nat.le_refl _,?_⟩,?_,?_⟩
  · rw [pairRun,stopped P pm okm (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d e)),
      stopped D pn okn (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d e))]
  · simp [Program.paired,Program.together,okm,okn]
  · dsimp only
    rw [← em,← en]
    funext i
    cases i with
    | inl i => simp only [Program.route,ports,Sum.elim_inl]; cases r i <;> rfl
    | inr i => simp only [Program.route,ports,Sum.elim_inr]; cases u i <;> rfl

end ATL.Complexity.ATSRetained
