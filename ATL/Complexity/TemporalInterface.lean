import ATL.Complexity.TemporalReference

/-! The guard is the top operand for until. The indexed target
comes from one slot below it. Safety uses the top operand directly. -/
namespace ATL.Complexity.TemporalInterface
open WordISA WordPath TemporalPorts
variable (q m : Nat) (z : EndpointWriter.Output) (s : RegionProgram.State) (player : Bool)
local notation "A" => NextInterface.args q m z s
local notation "D" => NextInterface.memory z s WordRegion.blank WordRegion.zero

def arg (q : Nat) (s : RegionProgram.State) (player : Bool) : Fin q → Bool :=
  if player then RegionStack.peek s.mem else RegionStack.peek (RegionStack.pop s.mem)

def limit (N : Nat) := N*q+N+4*m+1

structure Live (N : Nat) : Prop where
  row : s.row < N
  depth : s.mem.top ≤ s.row
  ar : arity player ≤ s.mem.top
  ref : ∀ j, j < s.mem.top → s.mem.ids j < s.row
  bits : RegionHistory.Bits q s

variable {N : Nat} (h : Live q s player N)
include h

theorem valid (cap : q ≤ z.limit) (size : z.limit ≤ 2*m) :
    Valid A D player (limit q m N) := by
  have b := h.row
  have r := Nat.mul_le_mul_right q b
  rw [Nat.succ_mul] at r
  refine ⟨h.ar,h.depth,?_,cap,?_,h.ref _ ?_,?_⟩
  · change s.row ≤ N*q+N+4*m+1; omega
  · change z.limit+2*m ≤ N*q+N+4*m+1; omega
  · change s.mem.top-arity player < s.mem.top
    have := h.ar
    cases player <;> simp [arity] at * <;> omega
  · change s.row*q+q ≤ N*q+N+4*m+1; omega

theorem canonical :
    ∀ i : Fin q, (D).bits (base A D player+i.val) = (arg q s player i).toNat := by
  intro i
  have lt : s.mem.top-arity player < s.mem.top := by
    have := h.ar
    cases player <;> simp [arity] at * <;> omega
  have e := Nat.mul_le_mul_right q (h.ref _ lt)
  rw [Nat.succ_mul] at e
  have l : base A D player+q ≤ s.row*q := e
  have v := h.bits (base A D player+i.val) (by omega)
  change s.mem.bits (base A D player+i.val) = _
  have eq : arg q s player i = (s.mem.bits (base A D player+i.val) == 1) := by
    cases player <;> rfl
  rw [eq]
  generalize s.mem.bits _ = b at v ⊢
  have : b = 0 ∨ b = 1 := by omega
  rcases this with e | e <;> rw [e] <;> rfl

end ATL.Complexity.TemporalInterface
