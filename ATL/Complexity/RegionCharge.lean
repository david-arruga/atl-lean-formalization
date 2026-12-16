import ATL.Complexity.RegionHistory

/-! Follow actual scheduler states when charging temporal calls.
The bill combines setup transitions, dispatches, copy transitions,
writer allowances, graph allowances and a final projection. -/
namespace ATL.Complexity.RegionCharge
open Encoding EndpointDirectory RegionBank WordPath RegionProgram RegionStack SharedTable
open Instructions (Op)
variable {q k p : Nat}

def temporal (d : Table q p) (m : Nat) (v : Mem) : Op k p → Nat
  | .next c | .always c => 10*m+1+SharedCosts.graph d c (fun _ => true)
  | .until c => 10*m+1+SharedCosts.graph d c (peek v)
  | _ => 0

def fee (d : Table q p) (m : Nat) (os : Array (Op k p)) (z : State) :=
  if h : z.row < os.size then q+1+temporal d m z.mem os[z.row] else 0

def meter (A : Machine State) (f : State → Nat) : Nat → State → Nat
  | 0, _ => 0
  | n+1, z => f z + meter A f n (A.tick z)

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => spec x
local notation "I" => Op x.players.val x.atoms.val

theorem single (os : Array (I)) (z : State) : fee D M os z ≤ 85*M := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h (c : Vector Bool K) (P : Fin Q → Bool) : SharedCosts.graph D c P ≤ 66*M+6 :=
    (TableBudget.bounds x (SparseEval.read c) P).2.2
  have t (o : I) : temporal D M z.mem o ≤ 76*M+7 := by
    cases o <;> simp only [temporal] <;> first | omega |
      (apply Nat.le_trans (Nat.add_le_add_left (h _ _) _); omega)
  rw [fee]
  split
  · exact Nat.le_trans (Nat.add_le_add_left (t _) _) (by omega)
  · omega

theorem bill (os : Array (I)) (A : Machine State) (n : Nat) (z : State) :
    meter A (fee D M os) n z ≤ 85*M*n := by
  induction n generalizing z with
  | zero => simp [meter]
  | succ n ih =>
    rw [meter,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih _) (single x os z)

variable (u : IndexKernel.Input) (ids bits : IndexMemory.Bank)
  (f : InputFormula x.players.val x.atoms.val)
local notation "L" => f.decode.nodeCount
local notation "O" => RegionRoot.code f
local notation "A" => machine (pack (spec x)) x.game.transitionCount u (RegionRoot.code f)

theorem accounted :
    ∃ w, Path A ((L)*Q+(L)) (RegionRoot.init ids bits) (L) ⟨L,w⟩ ∧
      Holds w (L) [SparseEval.eval x f] ∧ RegionHistory.Bits Q ⟨L,w⟩ ∧
      Q*(K+2)+1 + meter A (fee D M O) (L) (RegionRoot.init ids bits) + Q ≤
        Q*K+3*Q+1+85*M*(L) := by
  obtain ⟨w,p,h⟩ := RegionRoot.path u ids bits x f
  refine ⟨w,p,h,RegionHistory.preserved _ _ _ _ p (RegionHistory.initial _ _),?_⟩
  have := bill x O A (L) (RegionRoot.init ids bits)
  rw [Nat.mul_add]
  omega

end ATL.Complexity.RegionCharge
