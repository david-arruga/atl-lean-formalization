import ATL.Complexity.HardClauseCost

/-! Quadratic in the common dimension, with the atom width explicit. -/
namespace ATL.Complexity.HardPayload
open HardLogic HardNames HardField HardTriple HardRules ClaimGame
variable {p n a : Nat} (b r : Nat)
local notation "B" => (b+20)
local notation "Q" => (r*B)
local notation "U" => (r*Q)
open HardFold HardFieldCost HardClauseCost
variable (M : Machine n a) (N : Names n a p) (d : Nat) (w : List Bool)

theorem pair (x y : F p) :
    (both x y).payloadBits b = x.payloadBits b + y.payloadBits b + 12 := by
  simp only [both,CTL.Formula.payloadBits]
  omega

theorem arrow (x y : F p) :
    (imp x y).payloadBits b = x.payloadBits b + y.payloadBits b + 6 := by
  simp only [imp,CTL.Formula.payloadBits]
  omega

theorem initial (hd : d+2 ≤ r) (hw : w.length+1 ≤ r) :
    (HardSeed.seed M N d w).payloadBits b ≤ 17*U := by
  have hr : 1 ≤ r := by omega
  have h := levels b r hr
  have l : (List.range (w.length+1)).length ≤ r := by simpa using hw
  let addr := equals N.place (d+2)
  have he (j : Nat) : (addr j).payloadBits b ≤ 4*Q := eqBits b r hr _ _ j hd
  have neg := any_bound b r (N.tag .center) _ addr 4 Q l hr h.1 (fun j _ => he j)
  have pos := all_bound b r (N.tag .center) _ (fun j =>
    imp (addr j) (.atom (N.cell (HardSeed.start M w j)))) 5 Q l hr h.1 (by
      intro j _
      have := he j
      simp only [imp,CTL.Formula.payloadBits]
      omega)
  unfold addr at neg pos
  simp only [HardSeed.seed,pair,arrow,CTL.Formula.payloadBits]
  omega

theorem bound (hd : d+2 ≤ r) (hw : w.length+1 ≤ r)
    (hc : cellCount n a ≤ r) (ht : tripleCount n a ≤ r) (hs : 3+a ≤ r) (hn : n ≤ r) :
    (formula M N d w).payloadBits b ≤ 220*U := by
  have hr : 1 ≤ r := by omega
  have h := levels b r hr
  have := initial b r M N d w hd hw
  have := table b r M N hr hc ht
  have := unique b r N hr hc
  have := finalCell b r M N hr hs hn
  have := offsets b r N hr d hd
  have := clock b r hr N.time d (by omega)
  have := eqBits b r hr N.time d 0 (by omega)
  have := eqBits b r hr N.time d (Circular.horizon d) (by omega)
  simp only [formula,rule,pair,arrow,ag,CTL.Formula.payloadBits]
  omega

end ATL.Complexity.HardPayload
