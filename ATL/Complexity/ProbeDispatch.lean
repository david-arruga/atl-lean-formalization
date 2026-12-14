import ATL.Complexity.InputLookup

/-! Dispatch a time-zero input probe to a silent row continuation. -/
namespace ATL.Complexity.ProbeDispatch
open Transducer Adjacent RegisterMove BinaryCounter RegisterAccess RegisterBranch
open InputLookup

namespace Branch
variable (R : Routine) (K : Option Bool → Routine)

abbrev size := 2 + ((9+R.n) + ((K none).n + ((K (some false)).n + (K (some true)).n)))

def exit (b : Bool) : Fin (size R K) :=
  Fin.castAdd _ (if b then (1 : Fin 2) else 0)

def slot : (b : Option Bool) → Fin (K b).n → Fin (size R K)
  | none, q => Fin.natAdd 2 (Fin.natAdd (9+R.n) (Fin.castAdd _ q))
  | some false, q => Fin.natAdd 2 (Fin.natAdd (9+R.n)
      (Fin.natAdd (K none).n (Fin.castAdd _ q)))
  | some true, q => Fin.natAdd 2 (Fin.natAdd (9+R.n)
      (Fin.natAdd (K none).n (Fin.natAdd (K (some false)).n q)))

def enter (b : Option Bool) (q : Fin (K b).n) : Fin (size R K) :=
  if (K b).runOn.halt q then exit R K ((K b).readFlag q) else slot R K b q

def route (q : Fin (9+R.n)) : Fin (size R K) :=
  if (Scan.control R).halt q then slot R K (decode q.val) (K (decode q.val)).runOn.start
  else Fin.natAdd 2 (Fin.castAdd _ q)

private def dispatch {a b : Nat} {α : Type} (f : Fin a → α) (g : Fin b → α) :
    Fin (a+b) → α := Fin.addCases (motive := fun _ => α) f g

def machine : Transducer (size R K) 1 where
  start := route R K (Scan.control R).start
  halt := dispatch (fun _ : Fin 2 => true) (fun _ => false)
  transition q a s :=
    let arm := fun b x => retarget (enter R K b) ((K b).runOn.transition x a s)
    dispatch (fun _ : Fin 2 => ⟨q,.stay,s,.stay,none⟩)
      (dispatch (fun x => retarget (route R K) ((Scan.control R).transition x a s))
        (dispatch (arm none) (dispatch (arm (some false)) (arm (some true))))) q

theorem scan_sim : (machine R K).Simulates (Scan.control R) (route R K) := by
  intro w z live
  have e : route R K z.control = Fin.natAdd 2 (Fin.castAdd _ z.control) := by
    simp [route,live]
  simp only [tick,relabel,machine,e,dispatch,Fin.addCases_left,Fin.addCases_right,
    live,Bool.false_eq_true,if_false,retarget]

theorem arm_sim (b : Option Bool) :
    (machine R K).Simulates (K b).runOn (enter R K b) := by
  intro w z live
  have e : enter R K b z.control = slot R K b z.control := by simp [enter,live]
  match b with
  | none | some false | some true =>
    simp only [tick,relabel,machine,e,slot,dispatch,Fin.addCases_left,Fin.addCases_right,
      live,Bool.false_eq_true,if_false,retarget]

theorem live : (Scan.control R).halt (Scan.control R).start = false := by
  simp [Scan.control,rightLabel]

def routine : Routine where
  n := size R K
  runOn := machine R K
  exit := exit R K
  readFlag q := q.val == 1
  live := by simp [machine,route,live,dispatch]
  final b := by simp [machine,exit,dispatch]
  decode b := by cases b <;> rfl

theorem handoff (b : Option Bool) :
    route R K (Scan.result R b) = enter R K b (K b).runOn.start := by
  have done : (Scan.control R).halt (Scan.result R b) = true := by
    simp [Scan.control,Scan.result,Scan.localState]
    omega
  simp only [route,done,if_true,enter,(K b).live,Bool.false_eq_true,if_false]
  exact congrArg (fun x => slot R K x (K x).runOn.start) (Scan.decoded R b)

theorem finish (b : Option Bool) (f : Bool) :
    enter R K b ((K b).exit f) = exit R K f := by
  simp [enter,(K b).final,(K b).decode]

theorem execute {w : List Bool} {i : Position w} {lo home : Nat} {t u v : Tape}
    {b : Option Bool} {f : Bool}
    (scan : Silent (Scan.control R) lo home (cell i (Scan.control R).start home t)
      (cell i (Scan.result R b) home u))
    (arm : Exec i lo home (K b) u v f) : Exec i lo home (routine R K) t v f := by
  have a := Silent.transfer scan (scan_sim R K) (by
    intro e
    have eq : (Scan.control R).start = Scan.result R b := congrArg Internal.control e
    have h := congrArg Fin.val eq
    simp [Scan.control,rightLabel,Scan.result,Scan.localState] at h
    omega)
  have z := Silent.transfer arm (arm_sim R K b) (by
    intro e
    exact (K b).distinct f (congrArg Internal.control e))
  have first : Silent (machine R K) lo home
      (cell i (route R K (Scan.control R).start) home t)
      (cell i (route R K (Scan.result R b)) home u) := a
  have last : Silent (machine R K) lo home
      (cell i (enter R K b (K b).runOn.start) home u)
      (cell i (enter R K b ((K b).exit f)) home v) := z
  rw [handoff] at first
  rw [finish] at last
  exact first.trans last

end Branch

open ClaimGame ClaimGame.Stream

/-- The gate supplies a runtime request flag. A false flag skips the scan. -/
def choose (K : Option Bool → Routine) (b : Bool) :=
  if b then Branch.routine (InputLookup.step 1) K else K none

def program (gate : Routine) (K : Option Bool → Routine) :=
  Control.branch gate (choose K)

variable {c n a H : Nat} {w : List Bool} {t u : Tape} {gate : Routine}

/-- Slot 3 needs a specific value only when a read is requested. -/
def Loaded (c : Nat) (w : List Bool) (t : Tape) (req : Option Nat) : Prop :=
  ∀ x, req = some x → ∃ xs, xs.length = widthAt c w ∧
    Stores t (offset c 3 w) xs ∧ value xs = x

structure Entry (c : Nat) (w : List Bool) (t u : Tape) (req : Option Nat) : Prop where
  valid : Valid c 5 w u
  frame : Transfer.Unchanged c 3 3 w t u
  effect : match req with
    | none => u = t
    | some _ => Stores u (offset c 3 w) (Multiply.cleared c w)

theorem Entry.clock {req : Option Nat} (e : Entry c w t u req)
    {k : Nat} {ds : List Bool} (size : ds.length = widthAt c w)
    (clock : Stores t (offset c (ClockRound.target k) w) ds) :
    Stores u (offset c (ClockRound.target k) w) ds := by
  have ne : ClockRound.target k ≠ 3 := by
    unfold ClockRound.target ClockPower.slot
    split <;> simp <;> split <;> decide
  exact e.frame.other ne ne size clock

/-- The entry tape is independent of the continuations. The branch
runs the continuation chosen by the semantic probe on that tape. -/
theorem select (node : Node n a H) (valid : Valid c 5 w t)
    (loaded : Loaded c w t (request node))
    (flagRun : Exec (0 : Position w) (offset c 0 w) (offset c 4 w) gate t t
      (request node).isSome) :
    ∃ u, Entry c w t u (request node) ∧
      ∀ (K : Option Bool → Routine) (v : Tape) (f : Bool),
        Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (K (probe w node)) u v f →
        Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (program gate K) t v f := by
  unfold probe
  cases eq : request node with
  | none =>
    rw [eq] at flagRun
    exact ⟨t,⟨valid,fun _ _ _ => rfl,rfl⟩,fun K _ _ arm =>
      Exec.branching (choose K) flagRun arm⟩
  | some x =>
    obtain ⟨xs,len,stored,val⟩ := loaded x eq
    rw [eq] at flagRun
    obtain ⟨u,scan,ok,clear,frame⟩ :=
      lookup 0 (by decide : 3 < 4) (by decide) valid len stored
    rw [Fin.val_zero,Nat.zero_add,val] at scan
    refine ⟨u,⟨ok,frame,clear⟩,?_⟩
    intro K v f arm
    have low : offset c 0 w ≤ offset c 3 w := by unfold offset; omega
    exact Exec.branching (choose K) flagRun
      (Branch.execute (InputLookup.step 1) K (scan.widen low (Nat.le_refl _)) arm)

/-- A silent continuation may update other registers. Its clock
preservation is an explicit obligation of the caller. -/
theorem chain_probe {z k s : Nat} {M : Transducer z 1}
    (node : Node n a (deadline k w.length)) (K : Option Bool → Routine)
    (first : M.FirstHalt w s) (input : (M.run w s).input = 0)
    (head : (M.run w s).head = offset c 4 w)
    (tape : (M.run w s).tape = t) (valid : Valid c 5 w t)
    (loaded : Loaded c w t (request node))
    (flagRun : Exec (0 : Position w) (offset c 0 w) (offset c 4 w) gate t t
      (request node).isSome)
    {ds : List Bool} (size : ds.length = widthAt c w)
    (clock : Stores t (offset c (ClockRound.target k) w) ds)
    (val : value ds = deadline k w.length)
    (post : Tape → Bool → Prop)
    (arm : ∀ u, Entry c w t u (request node) →
      Stores u (offset c (ClockRound.target k) w) ds →
      ∃ v f, Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (K (probe w node)) u v f ∧
        Stores v (offset c (ClockRound.target k) w) ds ∧ post v f) :
    let R := program gate K
    let N := M.chain R.runOn
    ∃ b v f, N.FirstHalt w b ∧
      N.run w b = cell 0 (rightLabel z (R.exit f)) (offset c 4 w) v ∧
      Stores v (offset c (ClockRound.target k) w) ds ∧ value ds = deadline k w.length ∧
      post v f ∧ N.output w b = M.output w s ∧ N.space w b = M.space w s := by
  obtain ⟨u,e,run⟩ := select node valid loaded flagRun
  obtain ⟨v,f,exec,keep,done⟩ := arm u e (e.clock size clock)
  obtain ⟨b,hb,eq,out,space⟩ := (run K v f exec).chain_run first input head tape
  exact ⟨b,v,f,hb,eq,keep,val,done,out,space⟩

/-- Claim rows can obtain their flag from a nondestructive test of
the time register. The address register is consulted only at time zero. -/
theorem claim_gate {j : Nat} {xs : List Bool} (time : Fin (H+1))
    (index : Circular.Index H) (x : Cell n a)
    (left : j < 4) (valid : Valid c 5 w t) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) (val : value xs = time.val) :
    Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (call false (4-j)) t t
      (request (.claim time index x)).isSome := by
  have test := slot_call (i := (0 : Position w)) false valid left (by decide) len stored
    (show offset c 0 w ≤ offset c j w by unfold offset; omega)
  unfold updated at test
  have eq : layout (offset c j w) xs t = t := stored
  rw [test_digits,eq] at test
  have flagEq : flag false xs = (request (.claim time index x)).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [zero_iff,val]
    rcases time with ⟨_ | m,h⟩
    · exact iff_of_true rfl rfl
    · simp [request]
  rwa [flagEq] at test

theorem bypass (node : Node n a H) (skip : request node = none) :
    Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (pureFlag false) t t
      (request node).isSome := by
  rw [skip]
  exact pure_exec false (by unfold offset; omega)

end ATL.Complexity.ProbeDispatch
