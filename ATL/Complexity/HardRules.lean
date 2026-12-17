import ATL.Complexity.HardSeed

/-! The global rule constrains all reachable cells. Time zero allows
a serial self-loop. The root fixes the deadline but leaves the address free. -/
namespace ATL.Complexity.HardRules
open HardNames HardLogic HardField HardAddress HardTriple ClaimGame Circular

variable {n a p : Nat} (M : Machine n a) (N : Names n a p) (d : Nat) (w : List Bool)

def movement :=
  every (N.tag .center) (enumerate branches) fun t =>
    HardStep.move N.place d (.atom (N.tag t)) t

def rule :=
  let zero := equals N.time d 0
  both (oneHot N) (both (imp zero (HardSeed.seed M N d w))
    (imp (.neg zero) (both (HardStep.clock N.time d) (both (movement N d) (localCheck M N)))))

def accepting :=
  anyOf (N.tag .center) (enumerate (symbols a)) fun b =>
    anyOf (N.tag .center) ((List.finRange n).filter fun q => M.answer q == some true)
      fun q => .atom (N.cell ⟨b,some q⟩)

def formula := both (equals N.time d (horizon d)) (both (accepting M N) (ag (rule M N d w)))

variable {S : Type} (G : Graph S p) (s : S)

theorem accept_iff : sat G s (accepting M N) ↔
    ∃ b q, M.answer q = some true ∧ G.label s (N.cell ⟨b,some q⟩) := by
  simp [accepting]

theorem movement_iff (i : Index (horizon d)) (hi : Holds G s N.place (d+2) i.val) :
    sat G s (movement N d) ↔ ∀ t u, G.edge s u → G.label u (N.tag t) →
      Holds G u N.place (d+2) (offset i t).val := by
  simp only [movement,all_iff,covers,true_implies,HardStep.move_iff G s N.place d i hi,atom]

theorem now (f : F p) (h : sat G s (ag f)) : sat G s f := by
  obtain ⟨t,edge⟩ := G.serial s
  obtain ⟨π,hπ,_⟩ := path G s edge
  exact hπ.1 ▸ (h π hπ 0)

theorem later (f : F p) (h : sat G s (ag f)) (u : S) (edge : G.edge s u) :
    sat G u (ag f) := by
  intro π hπ j
  let q : Nat → S := fun k => Nat.casesOn k s π
  have pq : CTL.PathFrom G.edge s q := by
    refine ⟨rfl,?_⟩
    intro k
    cases k with
    | zero => exact (show G.edge s (π 0) by rw [hπ.1]; exact edge)
    | succ k => exact hπ.2 k
  exact h q pq (j+1)

end ATL.Complexity.HardRules
