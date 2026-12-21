import ATL.Encoding.ArrivalMeasureDirectory

/-! Cancel the query exactly. The query bits remain in place below the
new model. They are present in the complete output length. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

theorem packed (x : GameInput) :
    Engine.word (Engine.finalDeck x) = Shared.encode (Shared.pack x) := by
  have g := Feed.same (encodeGame x)
  rw [Feed.write,parse_eq,decodeGame_encode,Shared.write,decodeGame_encode] at g
  rw [Engine.output]
  exact Option.some.inj ((Feed.ok x).symm.trans g)

theorem cancel (x : GameInput) :
    Engine.moves (Engine.finalDeck x) + x.formula.payloadBits (indexWidth x.atoms.val) =
      (Shared.encode (Shared.pack x)).length+1 := by
  rw [← packed]
  have e : (Engine.finalDeck x).aux.input = putTree x.formula [] := rfl
  simp only [Engine.moves,Engine.word,List.length_append,List.length_reverse,e,
    putTree_length,List.length_nil]
  omega

theorem transfer (x : GameInput) :
    let B := units x
    Engine.moves (Engine.finalDeck x) ≤ B^3+5*B^2+3*B+5 := by
  intro B
  obtain ⟨k,q,m,u,_⟩ := scale x
  have eq : Prime.total x = (output x).states.val := by rw [Prime.total,capacity_eq]
  obtain ⟨d,w⟩ := widths x
  rw [eq] at u w
  have a := Nat.mul_le_mul u d
  have b := Nat.mul_le_mul q (show x.atoms.val+x.players.val ≤ B by unfold B units; omega)
  have c := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_succ_le k) m)
    (Nat.add_le_add_left w 3)
  have h := Shared.dict_bound x
  have g := cancel x
  rw [Shared.length] at g
  simp only [Shared.pack] at g
  have z : x.players.val+x.atoms.val+x.states.val ≤ B := by unfold B units; omega
  unfold B at *
  rw [Nat.mul_add (units x*units x),Nat.mul_comm _ 3] at c
  rw [Nat.pow_succ _ 2,Nat.pow_two]
  omega

end ATL.Encoding.Listed.Forward.Measure
