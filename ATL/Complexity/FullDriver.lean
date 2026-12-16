import ATL.Complexity.FullBoot

/-! The complete language needs no rejection branch after validation.
Reverse execution returns a single region on the final alphabet. -/
namespace ATL.Complexity.FullDriver
open Encoding Instructions RegionPass RegionStack RegionTape ProgramIndex
  LocatedOps DecisionLink DecisionSeq IndexedAtom RowOffsets RemainingMarks FullBoot

variable {n : Nat} (M : Machine n FrozenTrack.width) (x : GameInput)
local notation "Stack" => List (Report x.states.val)
local notation "OpX" => Op x.players.val x.atoms.val
local notation "L" => x.formula.decode.nodeCount

abbrev prev := wide IndexedLoop.prev
abbrev cycle := DecisionCycle.loop M prev
abbrev driver := follow prev (cycle M)

def Step (o : OpX) (b : Nat) : Prop :=
  ∀ (i : Nat), i ∈ ProgramIndex.startsAt x → ∀ r, (encodeGame x).drop i = put o r →
    ∀ st out : Stack, st.length < L → RegionStack.step x o st = some out →
      ∃ t ≤ b, Call M i (FrozenTrack.base x st) t true i (FrozenTrack.base x out)

def Local (b : Nat) := ∀ o, Step M x o b

variable {M x} {b : Nat}

theorem iterate (body : Local M x b) {is : List Nat} {os : List OpX} {st out : Stack}
    (align : Aligned (encodeGame x) is os) (sites : ∀ i ∈ is, i ∈ startsAt x)
    (room : st.length + os.length ≤ L) (runOk : run x os st = some out)
    (j : Nat) (js : List Nat) (eq : is = j :: js) (pend : Pending (layout x st) j js) :
    ∃ t ≤ os.length*b+j+5+3*js.length,
      Call (cycle M) j (FrozenTrack.base x st) t true (-3) (FrozenTrack.base x out) := by
  induction align generalizing st j js with
  | nil => contradiction
  | @cons i o is os suffix rest ih =>
    cases eq
    rw [run,Option.bind_eq_some_iff] at runOk
    obtain ⟨mid,f,g⟩ := runOk
    obtain ⟨r,e⟩ := suffix
    rw [List.length_cons] at room
    have := growth x f
    obtain ⟨t,le,c⟩ := body o i (sites i (by simp)) r e st mid (by omega) f
    rw [List.length_cons,Nat.succ_mul]
    have h : Pending (layout x mid) i is := frame pend (by
      intro k l _
      unfold layout
      rw [keep _ _ _ l,keep _ _ _ l])
    cases is with
    | nil =>
      cases rest
      cases g
      exact ⟨_,by omega,DecisionCycle.done c (preserve (RowTrack.call (marks x) (done h)))⟩
    | cons j js =>
      obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
      obtain ⟨u,cap,p⟩ := ih (fun z m => sites z (List.mem_cons_of_mem _ m))
        (by omega) g j js rfl next
      exact ⟨_,by rw [List.length_cons]; omega,
        DecisionCycle.again c (preserve (RowTrack.call (marks x) hit)) p⟩

theorem compiled (body : Local M x b) :
    ∃ t ≤ L*b + (encodeGame x).length + 3 + 3*L,
      Call (driver M) (encodeGame x).length (wrap (DualIndex.tagged x)) t true (-3)
        (FrozenTrack.base x [RegionEval.eval x x.formula]) := by
  have a := iterate body (LocatedOps.program x) (by simp)
    (by simp [code_length]) (RegionStack.compiled x x.formula [])
  rw [List.length_reverse,code_length] at a
  have h := RemainingMarks.initial x
  have l := ReverseRoute.size x
  cases e : (startsAt x).reverse with
  | nil => exact False.elim (nonempty x e)
  | cons j js =>
    rw [e] at h l
    obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
    obtain ⟨t,le,c⟩ := a j js e next
    rw [List.length_cons] at l
    exact ⟨_,by omega,pass (preserve (RowTrack.call (marks x) hit)) c⟩

end ATL.Complexity.FullDriver
