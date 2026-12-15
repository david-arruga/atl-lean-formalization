import ATL.Encoding.RegionPass

/-! Composition over occurrences of the original six constructors. -/
namespace ATL.Encoding.RegionEval
open RegionPass

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Tree" => InputFormula x.players.val x.atoms.val

def atom (a : Fin x.atoms.val) : Report Q :=
  ⟨Vector.ofFn fun s => (x.rows s).labels[a.val],0,0⟩

def neg {q : Nat} (r : Report q) : Report q :=
  ⟨r.bits.map Bool.not,r.probes,r.sweeps⟩

def disj {q : Nat} (r t : Report q) : Report q :=
  ⟨Vector.ofFn fun s => atS r s || atS t s,r.probes+t.probes,r.sweeps+t.sweeps⟩

def eval : Tree → Report Q
  | .atom a => atom x a
  | .neg f => neg (eval f)
  | .disj f g => disj (eval f) (eval g)
  | .next c f => RegionPass.next x c (eval f)
  | .always c f => safety x c (eval f) Q
  | .until c f g => reach x c (eval f) (eval g) Q

theorem correct (f : Tree) : Represents (eval x f) (x.game.toModel.region f.decode) := by
  induction f with
  | atom a =>
    intro s
    simp only [eval,atS,atom,Vector.getElem_ofFn]
    rfl
  | neg f ih =>
    intro s
    simp only [eval,neg,atS,Vector.getElem_map,Bool.not_eq_true',InputFormula.decode,Model.region]
    simpa [atS] using not_congr (ih s)
  | disj f g ih jh =>
    intro s
    simp only [eval,atS,disj,Vector.getElem_ofFn,Bool.or_eq_true,InputFormula.decode,Model.region]
    exact or_congr (ih s) (jh s)
  | next c f ih => exact next_correct x c ih
  | always c f ih => exact safety_correct x c ih Q
  | «until» c f g ih jh => exact reach_correct x c ih jh Q

theorem semantic (f : Tree) (s : Fin Q) :
    atS (eval x f) s = true ↔ x.game.toModel.Satisfies f.decode s := by
  rw [← Model.region_eq_satisfies]
  exact correct x f s

theorem same : atS (eval x x.formula) x.start = x.check :=
  Bool.eq_iff_iff.mpr ((semantic ..).trans x.check_correct.symm)

def rounds {k p : Nat} (q : Nat) : InputFormula k p → Nat
  | .atom _ => 0
  | .neg f => rounds q f
  | .disj f g => rounds q f + rounds q g
  | .next _ f => rounds q f + 1
  | .always _ f => rounds q f + q
  | .until _ f g => rounds q f + rounds q g + q

theorem accounting (f : Tree) :
    Within x.game.transitionCount (eval x f) ∧ (eval x f).sweeps = rounds Q f := by
  induction f with
  | atom a => exact ⟨Nat.zero_le _,rfl⟩
  | neg f ih => exact ⟨ih.1,ih.2⟩
  | disj f g ih jh =>
    refine ⟨?_,by simp only [eval,disj,rounds,ih.2,jh.2]⟩
    simp only [eval,disj,Within,Nat.add_mul]
    exact Nat.add_le_add ih.1 jh.1
  | next c f ih => exact ⟨sweep_bound x c _ ih.1,congrArg Nat.succ ih.2⟩
  | always c f ih =>
    obtain ⟨b,e⟩ := safety_cost x c ih.1 Q
    exact ⟨b,e.trans (congrArg (· + Q) ih.2)⟩
  | «until» c f g ih jh =>
    obtain ⟨b,e⟩ := reach_cost x c ih.1 jh.1 Q
    rw [ih.2,jh.2] at e
    exact ⟨b,e⟩

theorem rounds_le {q k p : Nat} (pos : 0 < q) (f : InputFormula k p) :
    rounds q f ≤ f.decode.nodeCount * q := by
  induction f <;>
    simp only [rounds,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] <;> omega

theorem probes_le (f : Tree) :
    (eval x f).probes ≤ f.decode.nodeCount * Q * x.game.transitionCount := by
  obtain ⟨b,e⟩ := accounting x f
  unfold Within at b
  rw [e] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (rounds_le x.states.property f))

end ATL.Encoding.RegionEval
