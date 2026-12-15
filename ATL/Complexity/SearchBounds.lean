import ATL.Complexity.SearchMachine

/-! Costs for a single prepared row. Creating the stream and
transferring a result into the region stack are separate calls. -/
namespace ATL.Complexity.SearchBounds
open Encoding Block MaskRound SearchMachine SearchTape MenuLayout MenuSweep DecisionLink RegionPass

theorem limit {D E N : Nat} (h : D ≤ N) (g : E ≤ N) :
    cost D E ≤ 10*(N+2)^3 := by
  let k := N+2
  have a : replyCost D E ≤ 7*k^2 := by
    have le := Nat.mul_le_mul (show E ≤ k by unfold k; omega)
      (show 2*D+2+(2*E+6)+(2*D+3)+2 ≤ 7*k by unfold k; omega)
    rw [Nat.mul_left_comm,← Nat.pow_two] at le
    exact le
  have b : k ≤ k^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by unfold k; omega)
  have f : replyCost D E+(2*D+3)+2 ≤ 10*k^2 := by unfold k at *; omega
  have p := Nat.mul_le_mul (show E ≤ k by unfold k; omega) f
  rw [Nat.mul_left_comm,Nat.mul_comm k,← Nat.pow_succ] at p
  exact p

variable (x : GameInput) (s : Fin x.states.val)

theorem fits {w : Word} (h : decodeGame w = some x) :
    width (x.rows s).menus ≤ w.length ∧ entries (x.rows s).menus ≤ w.length := by
  refine ⟨?_,Nat.le_trans (GameBounds.local_entries x s) (GameBounds.decoded h).transitions⟩
  have a := GameBounds.one_le_sum (List.finRange x.states.val) (fun i => (x.rows i).size)
    (List.mem_finRange s)
  rw [(decodeGame_iff ..).mp h,encodeGame_length]
  simp only [width,seq_length,positive,putHeader_length,List.length_nil,Nat.add_zero]
  unfold GameRow.size at a ⊢
  omega

variable (c : Vector Bool x.players.val) (r : Report x.states.val)
  (a : Setup (x.rows s).menus (fun i => c[i.val]))

theorem prepared {w : Word} (h : decodeGame w = some x) :
    let t := outer a (RankPredecessor.hit x w s r) (fresh (x.rows s).menus)
    ∃ n ≤ 10*(w.length+2)^3, Call machine (head a) t n
      (atS (RegionPass.next x c r) s) (head a) t := by
  obtain ⟨u,v⟩ := fits x s h
  obtain ⟨n,l,p⟩ := search a (RankPredecessor.hit x w s r)
  rw [← RankPredecessor.bit x h]
  exact ⟨n,Nat.le_trans l (limit u v),p⟩

theorem scheduled {w : Word} (h : decodeGame w = some x) {ds es : Digits}
    (mem : (ds,es) ∈ CounterPairs.pairs (x.rows s).menus w.length) :
    let f := RankPredecessor.hit x w s r
    ∃ n ≤ 4*w.length+8, Call test (head a) (atPair a f ds es) n
      (!RankAgreement.agrees (x.rows s).menus (fun i => c[i.val]) (MenuOrdinal.value ds) (MenuOrdinal.value es)
        || f (MenuOrdinal.value es)) (head a) (moved a f ds es) := by
  obtain ⟨u,v⟩ := fits x s h
  obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hq,e⟩ := List.mem_map.mp m
  cases e
  have good := (CounterVisits.exact v).2.2
  have b := good _ hp
  have g := good _ hq
  have z := (bound g).2.1
  have call := visit a (RankPredecessor.hit x w s r) b g
  rw [DigitAgreement.correct _ b g] at call
  exact ⟨_,by omega,call⟩

end ATL.Complexity.SearchBounds
