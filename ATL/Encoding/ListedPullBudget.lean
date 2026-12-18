import ATL.Encoding.ListedPullCompiler

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

theorem tight_slots (w : Word) : (compile w).slots ≤ (compile w).bits := by
  rw [slots_eq]
  exact Nat.le_trans (by simpa using (front_ok w).space) (bits_range w).1

theorem decoded_total (x : Source) :
    (compile (encode x)).total = (execute (encode x)).2.total + (encode x).length := by
  have old : (compile (encode x)).previous = (execute (encode x)).2 :=
    congrArg Prod.snd (compatible _)
  have pay : (compile (encode x)).slots = (execute (encode x)).2.directories := by
    rw [process_on]
    exact slots_exact (prefixOf x) (putTree x.formula [])
  rw [Report.total,old,pay,bits_exact]
  unfold Meter.total
  omega

theorem bad_total (w : Word) (bad : decode w = none) : (compile w).total ≤ 4*w.length+2 := by
  have old : (compile w).previous = (execute w).2 := congrArg Prod.snd (compatible _)
  rw [Report.total,old]
  have := tight_slots w
  have := (bits_range w).2
  have := malformed_cost bad
  omega

theorem global (w : Word) : (compile w).total ≤ 2^(4*w.length+6) + w.length := by
  cases h : decode w with
  | none =>
    have le := Nat.lt_two_pow_self (n := 4*w.length+6)
    have := bad_total w h
    omega
  | some x =>
    rw [(decode_iff ..).mp h,decoded_total]
    exact Nat.add_le_add_right (exponential _) _

theorem bad_query (g : Frame) (u : Word)
    (bad : ¬ ∃ f : InputFormula g.players.val g.atoms.val, u = putTree f []) :
    let w := frame.bits g ++ u
    (compile w).result = .malformed ∧ (compile w).previous.directories = 0 ∧
    (compile w).slots = g.states.val * (g.players.val+1) ∧
    (compile w).total ≤ 4*w.length+2 := by
  have no := mt (syntax_iff g u).mp bad
  have err : run (frame.bits g ++ u) = .malformed := by
    simp only [run,frame.roundTrip,if_neg no]
  refine ⟨(result_eq _).trans err,?_,slots_exact g u,bad_total _ ((malformed_iff _).mp err)⟩
  change (compile (frame.bits g ++ u)).previous.directories = 0
  have old := congrArg Prod.snd (compatible (frame.bits g ++ u))
  dsimp only at old
  rw [old]
  simp only [execute,frame.roundTrip,if_neg no]

end ATL.Encoding.Listed.Wire.Pull
