import ATL.Encoding.RegionStack

/-! Upper bounds for every instruction boundary, including the state
immediately after the last pop. Counts concern the explicit evaluation stack. -/
namespace ATL.Encoding.StackBounds
open Instructions RegionPass RegionEval RegionStack

variable {q : Nat}

def work (st : List (Report q)) := (st.map Report.probes).sum
def sweeps (st : List (Report q)) := (st.map Report.sweeps).sum

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Tree" => InputFormula x.players.val x.atoms.val
local notation "Instr" => Op x.players.val x.atoms.val
local notation "Stack" => List (Report Q)

theorem safety_mono (c : Vector Bool x.players.val) (r : Report Q) (i : Nat) :
    r.probes ≤ (safety x c r i).probes ∧ r.sweeps ≤ (safety x c r i).sweeps := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ i ih =>
    rw [safety]
    exact ⟨Nat.le_trans ih.1 (Nat.le_add_right ..),Nat.le.step ih.2⟩

theorem reach_mono (c : Vector Bool x.players.val) (r t : Report Q) (i : Nat) :
    r.probes+t.probes ≤ (reach x c r t i).probes ∧
    r.sweeps+t.sweeps ≤ (reach x c r t i).sweeps := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ i ih =>
    rw [reach]
    exact ⟨Nat.le_trans ih.1 (Nat.le_add_right ..),Nat.le.step ih.2⟩

theorem step_mono {op : Instr} {st out : Stack} (h : step x op st = some out) :
    work st ≤ work out ∧ sweeps st ≤ sweeps out := by
  unfold step at h
  split at h
  · cases h; simp [work,sweeps,atom]
  · cases h; simp [work,sweeps,neg]
  · cases h; simp [work,sweeps,disj,Nat.add_assoc]
  · cases h; simp only [work,sweeps,List.map_cons,List.sum_cons,RegionPass.next,sweep]; omega
  · rename_i c r st
    cases h
    obtain ⟨a,b⟩ := safety_mono x c r Q
    simp only [work,sweeps,List.map_cons,List.sum_cons]
    omega
  · rename_i c r t st
    cases h
    obtain ⟨a,b⟩ := reach_mono x c r t Q
    simp only [work,sweeps,List.map_cons,List.sum_cons]
    omega
  · contradiction

theorem run_mono {ops : List Instr} {st out : Stack} (h : run x ops st = some out) :
    work st ≤ work out ∧ sweeps st ≤ sweeps out := by
  induction ops generalizing st with
  | nil => cases h; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons op ops ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨mid,e,j⟩ := h
    obtain ⟨a,b⟩ := step_mono x e
    exact ⟨Nat.le_trans a (ih j).1,Nat.le_trans b (ih j).2⟩

theorem limits (f : Tree) (a b : List Instr) (eq : (code f).reverse = a ++ b) :
    ∃ st, run x a [] = some st ∧
      st.length * Q ≤ f.decode.nodeCount * Q ∧
      sweeps st ≤ f.decode.nodeCount * Q ∧
      work st ≤ f.decode.nodeCount * Q * x.game.transitionCount := by
  obtain ⟨st,left,size,right⟩ := prefix_safe x f a b eq
  have length := congrArg List.length eq
  rw [List.length_reverse,code_length,List.length_append] at length
  obtain ⟨pr,sw⟩ := run_mono x right
  simp only [work,sweeps,List.map_singleton,List.sum_singleton] at pr sw
  rw [(accounting x f).2] at sw
  exact ⟨st,left,Nat.mul_le_mul_right _ (by omega),
    Nat.le_trans sw (rounds_le x.states.property f),Nat.le_trans pr (probes_le x f)⟩

end ATL.Encoding.StackBounds
