import ATL.Encoding.ArrivalPrimeControl

/-! Top-symbol wiring commutes with every local step before return. -/
namespace ATL.Encoding.Listed.Forward.Prime
theorem source_step (x : Local.State Gauge.PC)
    (h : (Gauge.prog .source).final x.pc = false) :
    Local.step prog (source x) = source (Local.step (Gauge.prog .source) x) := by
  simp only [Local.step,source,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem count_step (x : Local.State Census.PC)
    (h : (Census.prog).final x.pc = false) :
    Local.step prog (count x) = count (Local.step (Census.prog) x) := by
  simp only [Local.step,count,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem target_step (x : Local.State Gauge.PC)
    (h : (Gauge.prog .target).final x.pc = false) :
    Local.step prog (target x) = target (Local.step (Gauge.prog .target) x) := by
  simp only [Local.step,target,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem address_step (x : Local.State Gauge.PC)
    (h : (Gauge.prog .address).final x.pc = false) :
    Local.step prog (address x) = address (Local.step (Gauge.prog .address) x) := by
  simp only [Local.step,address,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Forward.Prime
