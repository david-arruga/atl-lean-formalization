import ATL.Complexity.RegionBoot

/-! The reverse induction of IndexedLoop on the product alphabet.
A failed instruction stops immediately. Only successful traces
owe the final stack. Search distances telescope even on early exit. -/
namespace ATL.Complexity.RegionDriver
open Encoding Instructions RegionPass RegionStack RegionTape ProgramIndex
  LocatedOps DecisionLink DecisionSeq IndexedAtom RowOffsets RemainingMarks

variable {n : Nat} (M : Machine n RegionBuffer.width) (x : GameInput)
local notation "Stack" => List (Report x.states.val)
local notation "OpX" => Op x.players.val x.atoms.val
local notation "L" => x.formula.decode.nodeCount

abbrev prev := RegionLift.lift IndexedLoop.prev
abbrev cycle := DecisionCycle.loop M prev
abbrev driver := follow prev (cycle M)

/-- Wide counterpart of IndexedSwitch.Step. A rejected tag returns the
original stack. A successful step returns the new stack with blank work. -/
def Step (o : OpX) (accept : Bool) (b : Nat) : Prop :=
  ∀ (i : Nat), i ∈ ProgramIndex.startsAt x → ∀ r, (encodeGame x).drop i = put o r →
    ∀ st out : Stack, st.length < L → RegionStack.step x o st = some out →
      ∃ t ≤ b, Call M i (RegionLift.wrap (layoutAt x st)) t accept i
        (RegionLift.wrap (layoutAt x (if accept then out else st)))

def Local (testOp : OpX → Bool) (b : Nat) :=
  ∀ o, Step M x o (testOp o) b

variable {M x} {b : Nat} {testOp : Op x.players.val x.atoms.val → Bool}

theorem iterate (body : Local M x testOp b) {is : List Nat} {os : List OpX} {st out : Stack}
    (align : Aligned (encodeGame x) is os) (sites : ∀ i ∈ is, i ∈ startsAt x)
    (room : st.length + os.length ≤ L) (runOk : run x os st = some out)
    (j : Nat) (js : List Nat) (eq : is = j :: js) (pend : Pending (layout x st) j js) :
    ∃ t ≤ os.length*b+j+5+3*js.length, ∃ i v,
      Call (cycle M) j (RegionLift.wrap (layoutAt x st)) t (os.all testOp) i v ∧
        (os.all testOp = true → i = -3 ∧ v = RegionLift.wrap (layoutAt x out)) := by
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
    rw [List.length_cons,Nat.succ_mul,List.all_cons]
    cases a : testOp o with
    | false =>
      rw [a] at c
      exact ⟨_,by omega,_,_,DecisionCycle.reject prev c,by simp⟩
    | true =>
      rw [a,if_pos rfl] at c
      rw [Bool.true_and]
      have h : Pending (layout x mid) i is := frame pend (by
        intro k l _
        unfold layout
        rw [keep _ _ _ l,keep _ _ _ l])
      cases is with
      | nil =>
        cases rest
        cases g
        exact ⟨_,by omega,_,_,DecisionCycle.done c (RegionLift.call (RowTrack.call (marks x) (done h))),
          fun _ => ⟨rfl,rfl⟩⟩
      | cons j js =>
        obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
        obtain ⟨u,cap,k,v,p,y⟩ := ih (fun z m => sites z (List.mem_cons_of_mem _ m))
          (by omega) g j js rfl next
        exact ⟨_,by rw [List.length_cons]; omega,_,_,
          DecisionCycle.again c (RegionLift.call (RowTrack.call (marks x) hit)) p,y⟩

theorem compiled (body : Local M x testOp b) :
    ∃ t ≤ L*b + (encodeGame x).length + 3 + 3*L, ∃ i v,
      Call (driver M) (encodeGame x).length (RegionLift.wrap (DualIndex.tagged x)) t
        ((code x.formula).reverse.all testOp) i v ∧
      ((code x.formula).reverse.all testOp = true →
        i = -3 ∧ v = RegionLift.wrap (layoutAt x [RegionEval.eval x x.formula])) := by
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
    obtain ⟨t,le,k,v,c,p⟩ := a j js e next
    rw [List.length_cons] at l
    exact ⟨_,by omega,_,_,pass (RegionLift.call (RowTrack.call (marks x) hit)) c,p⟩

end ATL.Complexity.RegionDriver
