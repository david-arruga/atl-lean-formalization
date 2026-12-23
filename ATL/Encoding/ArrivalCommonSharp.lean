import ATL.Encoding.ArrivalCommonComparison
import ATL.Encoding.ListedGrowth

/-! The two width factors in the compact output budget can occur
simultaneously. The lower bound concerns this layout only. -/
namespace ATL.Encoding.Listed.Forward.Common
open Wire

theorem upper_bits (g : Bare.Game) :
    (encode (compact g)).length ≤ 19*N g*(indexWidth (N g))^2 := by
  let w := width (Bare.attach g)
  let v := indexWidth (N g)
  have size := fit g
  have le : w ≤ v := Preamble.mono (g.states.val+(Bare.attach g).game.transitionCount)
    (N g) (by omega)
  have p : 0 < w := indexWidth_pos _
  have s : w ≤ w^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ p
  have a : 10+w+(w+1)*(w+3) ≤ 19*v^2 := by
    have := Nat.pow_le_pow_left le 2
    rw [Nat.succ_mul,Nat.mul_add,← Nat.pow_two]
    omega
  apply Nat.le_trans (bit_budget g)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ a

/-- Player zero has a singleton menu. Every other player chooses a bit.
All full profiles loop, but their arrival identifiers are distinct. -/
def family (n : Nat) : Bare.Game where
  players := ⟨n+1,by omega⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := { labels := #v[true], menus := (Growth.grid n).menus, next := fun _ => 0 }

variable (n : Nat)

theorem family_input : N (family n) = 4*n+10+2^n := by
  let x := Bare.attach (family n)
  have e := congrArg List.length (Bare.input x)
  rw [Bare.inputBits,List.length_append,encodeGame_length,putTree_length,List.length_nil] at e
  have sizes : ((List.finRange (n+1)).map fun i =>
      ((Growth.grid n).menus i).val+1).sum = 2+n*3 := by
    rw [List.finRange_succ]
    simp [List.map_map,Row.menus,Growth.grid,Fin.succ_ne_zero,Function.comp_def,
      List.map_const',List.sum_replicate_nat]
  change N (family n)+4 = n+1+1+2+2+1+
    ((List.finRange 1).map fun _ => 1+((List.finRange (n+1)).map fun i => ((Growth.grid n).menus i).val+1).sum+entries (Growth.grid n).menus*1).sum+4 at e
  rw [Growth.per_state,List.map_const',List.length_finRange,List.sum_replicate_nat,
    Nat.one_mul,Nat.mul_one] at e
  rw [sizes] at e
  omega

theorem family_counts :
    localRefs (compact (family n)) = 1 ∧
    memberships (compact (family n)) = (n+1)*2^n ∧
    (compact (family n)).states.val = 1+2^n := by
  let x := Bare.attach (family n)
  have a : active x (0 : Fin 1) = n := by
    change Active.count (Growth.grid n).menus = n
    rw [Active.count,List.finRange_succ]
    simp [List.map_map,Active.mark,Row.menus,Growth.grid,Fin.succ_ne_zero,Function.comp_def,
      List.map_const',List.sum_replicate_nat]
  have r := reference_count x (0 : Fin 1)
  have m := stored_count x (0 : Fin 1)
  have cap : x.players.val = n+1 := rfl
  have deg : degree x (0 : Fin 1) = 2^n := Growth.per_state n
  rw [a] at r
  rw [a,deg,if_pos (show n < x.players.val by omega),Nat.add_comm,← Nat.succ_mul] at m
  refine ⟨?_,?_,?_⟩
  · change ((List.finRange 1).map fun i => refs (entry x i)).sum = _
    rw [List.finRange_succ]
    change refs (entry x (0 : Fin 1)) = _
    omega
  · change ((List.finRange 1).map fun i => stored (entry x i)).sum = _
    rw [List.finRange_succ]
    exact m
  · have e := states x
    rw [GameBounds.count_eq] at e
    change (compact (family n)).states.val =
      1+((List.finRange 1).map fun _ => entries (Growth.grid n).menus).sum at e
    rw [Growth.per_state,List.finRange_succ] at e
    exact e

theorem lower_bits :
    N (family n)*(indexWidth (N (family n)))^2 ≤
      256*(encode (compact (family n))).length := by
  let g := family n
  let w := indexWidth (compact g).states.val
  have large : n+1 ≤ w := by
    have le := indexWidth_fits (compact (family n)).states.val
    rw [(family_counts n).2.2] at le
    have h : 2^n < 2^w := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.one_pos)
      (by unfold w g; rw [(family_counts n).2.2]; exact le)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have small : N g ≤ 16*2^n := by
    have a : n < 2^n := Nat.lt_two_pow_self
    unfold g
    rw [family_input]
    omega
  have digits : indexWidth (N g) ≤ 4*(n+1) := by
    apply (indexWidth_le_iff ..).mpr
    refine ⟨by omega,Nat.le_trans small ?_⟩
    rw [show 16 = 2^4 by rfl,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pay : (n+1)*2^n*(n+1) ≤ (encode (compact g)).length := by
    rw [length]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul (Nat.le_of_eq (family_counts n).2.1.symm)
    exact Nat.le_trans large (Nat.le_add_left _ _)
  apply Nat.le_trans (Nat.mul_le_mul small (Nat.pow_le_pow_left digits 2))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 256 pay)
  rw [Nat.mul_pow,Nat.pow_two (n+1),show 4^2 = 16 by rfl,show 256 = 16*16 by rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem tight (cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧
      N g*(indexWidth (N g))^2 ≤ 256*(encode (compact g)).length ∧
      (encode (compact g)).length ≤ 19*N g*(indexWidth (N g))^2 :=
  ⟨family cutoff,by rw [family_input]; have : cutoff < 2^cutoff := Nat.lt_two_pow_self; omega,lower_bits cutoff,upper_bits _⟩

end ATL.Encoding.Listed.Forward.Common
