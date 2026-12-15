import ATL.Encoding.GameBounds

/-! Eager predecessor sweeps over stored truth vectors. Each table lookup
is charged by cpreStats, including the last reply examined. -/
namespace ATL.Encoding.RegionPass

structure Report (q : Nat) where
  bits : Vector Bool q
  probes : Nat
  sweeps : Nat
  deriving Repr, DecidableEq

variable {q : Nat}

def atS (r : Report q) (s : Fin q) := r.bits[s.val]

def Represents (r : Report q) (P : Fin q → Prop) := ∀ s, atS r s = true ↔ P s

def Within (m : Nat) (r : Report q) := r.probes ≤ r.sweeps * m

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Mask" => Vector Bool x.players.val

def probesAt (c : Mask) (r : Report Q) :=
  Vector.ofFn (x.game.cpreStats (fun i => c[i.val]) (atS r))

def sweep (c : Mask) (r : Report Q) (gate : Fin Q → Bool → Bool) : Report Q :=
  let v := probesAt x c r
  ⟨Vector.ofFn fun s => gate s v[s.val].1,
    r.probes + ((List.finRange Q).map fun s => v[s.val].2).sum,r.sweeps+1⟩

theorem sweep_bound (c : Mask) {r : Report Q} (gate : Fin Q → Bool → Bool)
    (b : Within x.game.transitionCount r) :
    Within x.game.transitionCount (sweep x c r gate) := by
  unfold Within at *
  simp only [sweep,Nat.succ_mul]
  apply Nat.add_le_add b
  apply GameBounds.sum_mono _ _ (fun s => FiniteCGS.actionProduct (x.game.moveCount s))
  intro s
  simpa only [probesAt,Vector.getElem_ofFn,Fin.eta] using
    (x.game.cpreStats_spec (fun i => c[i.val]) (atS r) s).2

theorem look (c : Mask) {r : Report Q} {P : Fin Q → Prop}
    (h : Represents r P) (s : Fin Q) :
    (probesAt x c r)[s.val].1 = true ↔ x.game.toModel.cpre (InputFormula.members c) P s := by
  have eq : (fun t => atS r t = true) = P := funext fun t => propext (h t)
  simp only [probesAt,Vector.getElem_ofFn,Fin.eta,(x.game.cpreStats_spec _ _ _).1,
    FiniteCGS.cpreBool_correct,eq]
  rfl

def next (c : Mask) (r : Report Q) := sweep x c r (fun _ z => z)

theorem next_correct (c : Mask) {r : Report Q} {P : Fin Q → Prop} (h : Represents r P) :
    Represents (next x c r) (x.game.toModel.cpre (InputFormula.members c) P) := by
  intro s
  simpa only [next,sweep,atS,Vector.getElem_ofFn,Fin.eta] using look x c h s

def safety (c : Mask) (r : Report Q) : Nat → Report Q
  | 0 => ⟨Vector.replicate Q true,r.probes,r.sweeps⟩
  | i+1 => sweep x c (safety c r i) fun s z => atS r s && z

def reach (c : Mask) (r t : Report Q) : Nat → Report Q
  | 0 => ⟨t.bits,r.probes+t.probes,r.sweeps+t.sweeps⟩
  | i+1 => sweep x c (reach c r t i) fun s z => atS t s || (atS r s && z)

theorem safety_correct (c : Mask) {r : Report Q} {P : Fin Q → Prop} (h : Represents r P)
    (i : Nat) : Represents (safety x c r i)
      (x.game.toModel.safeLayer (InputFormula.members c) P i) := by
  induction i with
  | zero => intro s; simp [safety,atS,Game.safeLayer]
  | succ i ih =>
    intro s
    rw [safety]
    simp only [sweep,atS,Vector.getElem_ofFn,Bool.and_eq_true,Game.safeLayer]
    exact and_congr (h s) (look x c ih s)

theorem reach_correct (c : Mask) {r t : Report Q} {P T : Fin Q → Prop}
    (h : Represents r P) (g : Represents t T) (i : Nat) :
    Represents (reach x c r t i) (x.game.toModel.untilLayer (InputFormula.members c) P T i) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    intro s
    rw [reach]
    simp only [sweep,atS,Vector.getElem_ofFn,Bool.or_eq_true,Bool.and_eq_true,
      Game.untilLayer,Game.untilStep]
    exact or_congr (g s) (and_congr (h s) (look x c ih s))

theorem safety_cost (c : Mask) {r : Report Q} (b : Within x.game.transitionCount r) (i : Nat) :
    Within x.game.transitionCount (safety x c r i) ∧
    (safety x c r i).sweeps = r.sweeps+i := by
  induction i with
  | zero => exact ⟨b,rfl⟩
  | succ i ih =>
    rw [safety]
    exact ⟨sweep_bound x c _ ih.1,congrArg Nat.succ ih.2⟩

theorem reach_cost (c : Mask) {r t : Report Q}
    (b : Within x.game.transitionCount r) (d : Within x.game.transitionCount t) (i : Nat) :
    Within x.game.transitionCount (reach x c r t i) ∧
    (reach x c r t i).sweeps = r.sweeps+t.sweeps+i := by
  induction i with
  | zero =>
    refine ⟨?_,rfl⟩
    simp only [Within,reach,Nat.add_mul]
    exact Nat.add_le_add b d
  | succ i ih =>
    rw [reach]
    exact ⟨sweep_bound x c _ ih.1,congrArg Nat.succ ih.2⟩

end ATL.Encoding.RegionPass
