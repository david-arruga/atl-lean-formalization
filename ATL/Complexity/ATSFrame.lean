import ATL.Encoding.ListedCachedBudget
import ATL.Encoding.GuardedRow

/-! MC-011. Isolate the cached listed-frame parser before tree parsing
and validation. This pass neither enumerates profiles nor invokes a
satisfiability oracle. The receipt survives failure of any component. -/
namespace ATL.Complexity.ATSFrame
open Encoding Listed Wire Pull Local

/-- Prefix counters from the cached reader, with the unused atom cache
discarded. The second projection counts header and cache preparation. -/
def scan (w : Word) : Job Frame × Nat :=
  let t := Header.prepareFrame w
  (Header.project Header.Ready.game t.1,t.2)

theorem scan_eq (w : Word) : (scan w).1 = frameJ w := Header.frame_eq w

theorem trace_eq (w : Word) : (scan w).1.trace = front w := by
  rw [scan_eq,(frame_ok w).erase]

/-- Indexed costs. Include a length pass, integer bookkeeping, field
attempts, actual bit pulls, directory slots, list and label operations,
header preparation and the arithmetic reserve for cached index reads.
The length pass and unary counts each get a full counter-width reserve.
The index reserve uses only fully collected codes, valid or invalid.
A truncated code still incurs its pulls and the failed attempt. -/
def charge (n : Nat) (j : Job Frame) (extra : Nat) :=
  let width := indexWidth n + 1
  (4*n+1) + width*(n+j.trace.bits) + j.trace.out.2 + j.trace.bits +
    j.trace.slots + j.work.total + extra + Header.reuse width j.work.indexCells

def parse (w : Word) : Guarded.Bill (Option (Frame × Word)) :=
  let n := w.length
  let t := scan w
  ⟨t.1.trace.out.1,charge n t.1 t.2⟩

theorem parse_out (w : Word) : (parse w).out = (frame.run w).1 := by
  simp only [parse,trace_eq,(front_ok w).erase]

theorem parse_iff (w : Word) (g : Frame) (r : Word) :
    (parse w).out = some (g,r) ↔ w = frame.bits g ++ r := by
  rw [parse_out,frame.exactRead]

theorem parse_cost_eq (w : Word) :
    (parse w).cost = charge w.length (frameJ w) (Header.prepareFrame w).2 := by
  simp only [parse,scan_eq]
  rfl

/-- Bounds for all counters, including when a later row fails. -/
theorem counters (w : Word) :
    let j := (scan w).1
    j.trace.out.2 ≤ w.length+1 ∧ j.trace.bits ≤ w.length ∧
    j.trace.slots ≤ j.trace.bits ∧ j.work.total ≤ 13*j.trace.bits ∧
    j.work.indexCells ≤ j.trace.bits ∧ (scan w).2 ≤ 4*w.length := by
  have t := front_ok w
  have e := t.erase
  have f := frame_ok w
  have c := Arithmetic.frame_cap w
  unfold Arithmetic.Cap at c
  rw [f.erase] at c
  simp only [scan_eq,f.erase,e]
  exact ⟨ScanCost.total (frame.bounded w),t.reads,by simpa using t.space,
    f.budget,c,Header.frame_extra w⟩

theorem parse_sharp (w : Word) :
    (parse w).cost ≤ (5 * indexWidth w.length + 31) * w.length + 2 := by
  obtain ⟨a,b,c,d,e,f⟩ := counters w
  have i := Nat.mul_le_mul_left (3*(indexWidth w.length+1)+2) (Nat.le_trans e b)
  have j := Nat.mul_le_mul_left (indexWidth w.length+1)
    (Nat.add_le_add_left b w.length)
  simp only [parse,charge,Header.reuse,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.one_mul] at i j ⊢
  omega

theorem parse_cost (w : Word) : (parse w).cost ≤ 40 * (w.length+1)^2 := by
  apply Nat.le_trans (parse_sharp w)
  have h : indexWidth w.length ≤ w.length+1 :=
    (indexWidth_le_iff ..).mpr ⟨Nat.succ_pos _,Nat.le_trans (Nat.le_succ _)
      (Nat.le_of_lt Nat.lt_two_pow_self)⟩
  have i := Nat.mul_le_mul_right w.length h
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,
    Nat.mul_one] at i ⊢
  omega

end ATL.Complexity.ATSFrame
