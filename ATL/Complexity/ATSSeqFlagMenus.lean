import ATL.Complexity.ATSSeqFlagPermit

/-! The two contiguous challenger ranges share one final delimiter.
Variable players each have two actions in false, true order. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT ATSFlagScan
variable {X : Type} {C : Context X} {m n p : X → Nat}
  {g : (x : X) → Instance (m x) (n x) (p x)} {s : Point n p}

theorem action (a : Ready C g) {f : (x : X) → State (n x) (p x) → Bool}
    (b : ∀ {Y : Type} (D : Context Y) (ρ : Y → X), Shift C D ρ →
      ∀ t : Point (fun y => n (ρ y)) (fun y => p (ρ y)), Named D t →
        Bit D (fun y => f (ρ y) (t y))) :
    Emit C (fun x => flags ((states (n x) (p x)).map (f x))) := by
  apply frame
  have eq (x : X) : (states (n x) (p x)).map (f x) =
      (states (n x) (p x)).flatMap (fun t => [f x t]) := by
    induction states (n x) (p x) with
    | nil => rfl
    | cons t xs ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
  simp only [eq]
  exact traverse a.period a.count (f:=fun x t => [f x t]) b

theorem variableFlags (a : Ready C g) (u : Named C s)
    {i : Variable m p} (v : Known C i) (d : Bool) :
    Emit C (fun x => flags (Seq.choices (g x) (s x) (some (i x)) d)) := by
  apply action a (f:=fun x => allowed (g x) (s x) (some (i x)) d)
  intro Y D ρ e t b
  exact variableBit (a.move e) (u.move e) (a:=fun y => i (ρ y)) (e v) d b

theorem variableMenu (a : Ready C g) (u : Named C s)
    {i : Variable m p} (v : Known C i) :
    Emit C (fun x => ATSFlagScan.menu (Seq.moves (g x) (s x) (some (i x)))) :=
  two (variableFlags a u v false) (variableFlags a u v true)

theorem clauseFlags (a : Ready C g) (u : Named C s)
    {i : Coord n} (v : Paid C i) :
    Emit C (fun x => flags (Seq.choices (g x) (s x) none (.inl (i x)))) := by
  apply action a (f:=fun x => allowed (g x) (s x) none (.inl (i x)))
  intro Y D ρ e t b
  exact challengeBit (fun y => g (ρ y)) (u.move e) (j:=fun y => i (ρ y)) (e v) b

theorem historyFlags (a : Ready C g) (u : Named C s)
    {i : Coord p} (v : Paid C i) :
    Emit C (fun x => flags (Seq.choices (g x) (s x) none (.inr (i x)))) := by
  apply action a (f:=fun x => allowed (g x) (s x) none (.inr (i x)))
  intro Y D ρ e t b
  exact historyBit (fun y => g (ρ y)) (u.move e) (j:=fun y => i (ρ y)) (e v) b

theorem challengerMenu (a : Ready C g) (u : Named C s) :
    Emit C (fun x => ATSFlagScan.menu (Seq.moves (g x) (s x) none)) := by
  change Emit C (fun x => ATSFlagScan.menu
    ((both (n x) (p x)).map (fun c : Var (n x) (p x) => Seq.choices (g x) (s x) none c)))
  simp only [ATSFlagScan.menu,pack,both,List.map_append,List.flatMap_append,List.flatMap_map]
  apply append _ (fixed C [false])
  apply append
  · exact enumerate a.count (f:=fun x i => true :: flags (Seq.choices (g x) (s x) none (.inl i)))
      (tag (clauseFlags (a.up a.count) (u.move (up a.count)) (i:=fun t => t.2) (index a.count)))
  · exact enumerate a.period (f:=fun x i => true :: flags (Seq.choices (g x) (s x) none (.inr i)))
      (tag (historyFlags (a.up a.period) (u.move (up a.period)) (i:=fun t => t.2) (index a.period)))

end ATL.Complexity.ATSRetained.Family.Level
