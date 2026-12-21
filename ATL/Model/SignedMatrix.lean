import ATL.Model.SignedInclusion
import ATL.Model.RelationDecision

/-! One matrix for two possibly different masks. In particular a
complementary dual modality does not call the old two-way test. -/
namespace ATL.RelationCheck.Signed
variable {q r p : Nat}
variable (X : Table q p) (Y : Table r p) (U : Table q p) (V : Table r p)

def check (D : Matrix q r) (s : Fin q) (t : Fin r) : Report :=
  let old := cell D s t
  let f := matchesAt (get D) (X.menu s) (Y.menu t)
  let b := matchesAt (fun v u => get D u v) (V.menu t) (U.menu s)
  ⟨old.result && f.result && b.result,old.reads + f.reads + b.reads⟩

def rounds : Nat → Matrix q r
  | 0 => tabulate (start X Y)
  | n+1 =>
    let D := rounds n
    tabulate (check X Y U V D)

theorem same (n : Nat) :
    rounds X Y X Y n = compute X Y true n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds,compute,ih]; rfl

variable {Agent : Type} (G : Model Agent (Fin q) (Fin p))
  (H : Model Agent (Fin r) (Fin p)) (C D : Agent → Prop)

theorem semantics (x : Represents G C X) (y : Represents H C Y)
    (u : Represents G D U) (v : Represents H D V) (n : Nat) :
    ∀ s t, get (rounds X Y U V n) s t = true ↔
      Model.Refinement.round G H (· = C) (· = D) n s t := by
  induction n with
  | zero =>
    intro s t
    rw [get,rounds,at_tabulate]
    exact initial G H C X Y x y s t
  | succ n ih =>
    intro s t
    let A := rounds X Y U V n
    let L := Model.Refinement.round G H (· = C) (· = D) n
    have f := correct G H C s t _ _ (x.menus s) (y.menus t) (get A) L ih
    have b := correct H G D t s _ _ (v.menus t) (u.menus s)
      (fun t s => get A s t) (fun t s => L s t) (fun t s => ih s t)
    rw [get,rounds,at_tabulate,check]
    simp only [Bool.and_eq_true,and_assoc]
    exact and_congr (ih s t) (and_congr f b)

theorem decides (x : Represents G C X) (y : Represents H C Y)
    (u : Represents G D U) (v : Represents H D V) (s t) :
    get (rounds X Y U V (q*r)) s t = true ↔
      G.NextInclusion H (· = C) (· = D) s t :=
  (semantics X Y U V G H C D x y u v _ s t).trans
    (Model.Refinement.inclusion_round _ _ _ _ _ _)

end ATL.RelationCheck.Signed
