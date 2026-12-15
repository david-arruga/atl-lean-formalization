import ATL.Complexity.HitCall

/-! Every bit required by GameQuery has a physical lookup at the
actual field address. These are separate calls with prepared boundaries. -/
namespace ATL.Complexity.HitSchedule
open Encoding RegionPass GameQuery WordAddress HitField DecisionLink ProfileRank

variable (x : GameInput) (s : Fin x.states.val) (r : Report x.states.val)

def offset (i : Nat) := start x s+i*indexWidth x.states.val

theorem addressEq (j : Joint (x.rows s).menus) :
    offset x s (rank (x.rows s).menus j) = address x s j := by
  rw [address,FlatTable.offset,from_zero]
  rfl

theorem field (j : Joint (x.rows s).menus) :
    ∃ v, (encodeGame x).drop (address x s j) = putIndex ((x.rows s).next j) v := by
  have p := WordAddress.read x (w := encodeGame x) (by simp) s j
  cases e : readIndex x.states.val ((encodeGame x).drop (address x s j)) with
  | none => rw [e] at p; contradiction
  | some a =>
    obtain ⟨i,v⟩ := a
    rw [e] at p
    have eq : i = (x.rows s).next j := Option.some.inj p
    subst i
    exact ⟨v,(readIndex_iff ..).mp e⟩

theorem each (n : Nat) (lt : n < (hits x s r).length) :
    let w := encodeGame x
    let j := offset x s n
    ∃ i : Fin x.states.val, ∃ t ≤ 8*(w.length+2)^2,
      (∃ v, w.drop j = putIndex i v) ∧
      Call HitCall.machine (top x.states.val) (tape w r j) t
        (hits x s r)[n] (top x.states.val+i.val+1) (tape w r j) := by
  obtain ⟨j,e⟩ := RankAgreement.onto (x.rows s).menus n (by rw [length] at lt; exact lt)
  subst n
  have pos : 0 < address x s j := by unfold address start; omega
  have cap := WordAddress.range x s j
  obtain ⟨v,g⟩ := field x s j
  have h := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have bit : (hits x s r)[rank (x.rows s).menus j] = atS r ((x.rows s).next j) := by
    have le : rank (x.rows s).menus j < (fullProfiles (x.rows s).menus).length := by
      rw [fullProfiles_length]; exact below _ _
    have a := at_rank (x.rows s).menus j
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at a
    simp [hits,a]
  dsimp only
  rw [addressEq,bit]
  exact ⟨_,_,HitCall.bound _ _ _ pos h cap,⟨v,g⟩,HitCall.call _ _ _ _ pos (by omega) v g⟩

end ATL.Complexity.HitSchedule
