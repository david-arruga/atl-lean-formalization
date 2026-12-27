import ATL.Complexity.ATSAdaptiveClass

/-! Boundary tests for the machine class. Copying an input to the oracle
requires one step per bit and one submission. The empty input still submits
an empty word. Ordinary machines use the same clock when embedded. -/
namespace ATL.Complexity
open Encoding ATSOracleTape
namespace InDelta2P

def echo : Table 3 0 where
  start := 0
  answer q := if q.val = 0 then none else some (q.val == 2)
  instruction _ s := match s with
    | .input b => .ordinary ⟨0,s,.right⟩ (some b)
    | _ => .ask 1 2

variable (O : Word → Bool)

theorem echo_prefix (w : Word) (t : Nat) (h : t ≤ w.length) :
    run echo O w t = ⟨⟨0,t,Machine.initialTape w⟩,w.take t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega)]
    have b := Machine.initialTape_get (a:=0) w t h
    simp only [tick,issue,echo,Fin.val_zero,if_true,b,Motion.offset,
      Int.natCast_succ,Option.toList_some]
    rw [List.take_succ_eq_append_getElem h]
    congr 2
    funext j
    split
    · subst j; exact b.symm
    · rfl

theorem echo_submits (w : Word) :
    ∃ f, issue echo (run echo O w w.length) = .query w f := by
  rw [echo_prefix O w _ (Nat.le_refl _)]
  have e := Machine.initialTape_blank (a:=0) w w.length (Or.inr (by omega))
  simp only [issue,echo,Fin.val_zero,if_true,e,List.take_length]
  exact ⟨_,rfl⟩

theorem echo_decides (w : Word) : observe echo O w (w.length+2) = some (O w) := by
  have e := Machine.initialTape_blank (a:=0) w w.length (Or.inr (by omega))
  rw [observe,run,run,echo_prefix O w _ (Nat.le_refl _)]
  simp only [tick,issue,echo,Fin.val_zero,if_true,e,List.take_length]
  cases O w <;> rfl

theorem of_oracle {L : Language} (np : InNP (fun u => O u = true))
    (spec : ∀ w, O w = true ↔ L w) : InDelta2P L := by
  refine ⟨O,np,3,0,1,echo,fun w => ⟨O w,?_,spec w⟩⟩
  rw [clock,Nat.pow_one,echo_decides]

theorem of_inNP {L : Language} (h : InNP L) : InDelta2P L := by
  classical
  have f : (fun w => decide (L w) = true) = L := by funext w; simp
  exact of_oracle (fun w => decide (L w)) (by rw [f]; exact h) (by simp)

theorem of_inP {L : Language} (h : InP L) : InDelta2P L := by
  obtain ⟨d,n,a,M,g⟩ := h
  refine of_sat ATSSAT.solve_iff (T:=ordinary M) (d:=d) ?_
  intro w
  rw [ordinary_observe]
  exact (M.decidesWithin_iff ..).mp g w

end InDelta2P
end ATL.Complexity
