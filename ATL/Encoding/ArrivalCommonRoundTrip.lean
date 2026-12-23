import ATL.Encoding.ArrivalCommonExcursion

namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical

theorem optimum (g : Bare.Game) :
    let w := encode (compact g)
    Minimum.Renamed g w ∧ Travel (place []) (distance w) (located w 0) ∧
    cost w = distance w + 4 ∧
    ∀ v n, Minimum.Renamed g v → Travel (place []) n (located v 0) → distance w ≤ n := by
  intro w
  have two : 2 ≤ w.length := by unfold w; rw [length]; omega
  refine ⟨(Minimum.renamed_minimum g).1,Travel.attainable _,?_,?_⟩
  · unfold cost distance; omega
  · intro v n ok h
    have le : w.length ≤ v.length := (Minimum.renamed_minimum g).2 v ok
    have := h.round_trip
    unfold distance; omega

theorem tape_obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      ∀ w n, Minimum.Renamed g w → Travel (place []) n (located w 0) →
        2 * (C * g.states.val^2 * (Bare.attach g).game.transitionCount) ≤ n := by
  obtain ⟨g,k,p,q,b,m,o⟩ := output_obstruction C cutoff
  refine ⟨g,k,p,q,b,m,?_⟩
  intro w n ok h
  have := Nat.lt_of_lt_of_le o ((Minimum.renamed_minimum g).2 w ok)
  have := h.round_trip
  omega

end ATL.Encoding.Listed.Forward.Common.LinearOutput
