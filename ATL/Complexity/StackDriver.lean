import ATL.Complexity.LocatedOps

/-! Local-to-global execution. The step hypothesis concerns a single
instruction on a bounded stack. It is not a machine existence claim. -/
namespace ATL.Complexity.StackDriver
open Encoding Instructions RegionPass RegionStack RegionTape ProgramIndex
  LocatedOps MarkedLoop DecisionLink

variable {n : Nat} (M : Machine n 21) (x : GameInput)
local notation "Stack" => List (Report x.states.val)
local notation "OpX" => Op x.players.val x.atoms.val
local notation "L" => x.formula.decode.nodeCount

def Handles (o : OpX) (b : Nat) : Prop :=
  ∀ (i : Nat), i ∈ startsAt x → ∀ r, (encodeGame x).drop i = put o r →
    ∀ st out : Stack, st.length < L → step x o st = some out →
      ∃ t ≤ b, Call M i (layout x st) t true i (layout x out)

def Local (b : Nat) := ∀ o : OpX, Handles M x o b

variable {M x} {b : Nat}

theorem simulate (body : Local M x b) {is : List Nat} {os : List OpX} {st out : Stack}
    (align : Aligned (encodeGame x) is os) (marks : ∀ i ∈ is, i ∈ startsAt x)
    (room : st.length + os.length ≤ L) (runOk : run x os st = some out) :
    ∃ t ≤ os.length*b, Actions M (layout x st) is t (layout x out) := by
  induction align generalizing st with
  | nil =>
    cases runOk
    exact ⟨0,Nat.zero_le _,.nil _⟩
  | @cons i o is os suffix _ ih =>
    rw [run,Option.bind_eq_some_iff] at runOk
    obtain ⟨mid,f,g⟩ := runOk
    obtain ⟨r,e⟩ := suffix
    rw [List.length_cons] at room
    have := growth x f
    obtain ⟨t,le,c⟩ := body o i (marks i (by simp)) r e st mid (by omega) f
    obtain ⟨u,cap,z⟩ := ih (fun j m => marks j (List.mem_cons_of_mem _ m)) (by omega) g
    refine ⟨_,?_,.cons c ?_ z⟩
    · rw [List.length_cons,Nat.succ_mul]; omega
    · intro k l _
      unfold layout
      rw [keep _ _ _ l,keep _ _ _ l]

theorem compiled (body : Local M x b) :
    ∃ t ≤ L*b + (encodeGame x).length + 3 + 3*L,
      Call (driver M) (encodeGame x).length (result x) t true (-3)
        (layout x [RegionEval.eval x x.formula]) := by
  have a := simulate body (LocatedOps.program x) (by simp)
    (by simp [code_length]) (RegionStack.compiled x x.formula [])
  rw [List.length_reverse,code_length] at a
  obtain ⟨t,le,c⟩ := a
  have h := RemainingMarks.initial x
  have l := ReverseRoute.size x
  cases e : (startsAt x).reverse with
  | nil => exact False.elim (nonempty x e)
  | cons j js =>
    rw [e] at c h l
    have y := execute h c
    rw [l] at y
    exact ⟨_,by omega,y⟩

end ATL.Complexity.StackDriver
