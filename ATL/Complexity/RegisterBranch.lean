import ATL.Complexity.RegisterAccess

/-! Conditional execution with a shared pair of Boolean exits. -/
namespace ATL.Complexity.RegisterBranch
open Transducer Adjacent RegisterMove BinaryCounter RegisterAccess

namespace Control

variable (R : Routine) (K : Bool → Routine)

abbrev size := 2 + (R.n + ((K false).n + (K true).n))

def exit (b : Bool) : Fin (size R K) :=
  Fin.castAdd _ (if b then (1 : Fin 2) else 0)

def slot : (b : Bool) → Fin (K b).n → Fin (size R K)
  | false, q => Fin.natAdd 2 (Fin.natAdd R.n (Fin.castAdd _ q))
  | true, q => Fin.natAdd 2 (Fin.natAdd R.n (Fin.natAdd (K false).n q))

def enter (b : Bool) (q : Fin (K b).n) : Fin (size R K) :=
  if (K b).runOn.halt q then exit R K ((K b).readFlag q) else slot R K b q

def route (q : Fin R.n) : Fin (size R K) :=
  if R.runOn.halt q then slot R K (R.readFlag q) (K (R.readFlag q)).runOn.start
  else Fin.natAdd 2 (Fin.castAdd _ q)

private def dispatch {a b : Nat} {α : Type} (f : Fin a → α) (g : Fin b → α) :
    Fin (a+b) → α := Fin.addCases (motive := fun _ => α) f g

def machine : Transducer (size R K) 1 where
  start := route R K R.runOn.start
  halt := dispatch (fun _ : Fin 2 => true) (fun _ => false)
  transition q a s :=
    dispatch (fun _ : Fin 2 => ⟨q,.stay,s,.stay,none⟩)
      (dispatch (fun x => retarget (route R K) (R.runOn.transition x a s))
        (dispatch
          (fun x => retarget (enter R K false) ((K false).runOn.transition x a s))
          (fun x => retarget (enter R K true) ((K true).runOn.transition x a s)))) q

theorem test_sim : (machine R K).Simulates R.runOn (route R K) := by
  intro w z live
  have e : route R K z.control = Fin.natAdd 2 (Fin.castAdd _ z.control) := by
    simp [route,live]
  simp only [tick,relabel,machine,e,dispatch,Fin.addCases_left,Fin.addCases_right,
    live,Bool.false_eq_true,if_false,retarget]

theorem arm_sim (b : Bool) :
    (machine R K).Simulates (K b).runOn (enter R K b) := by
  intro w z live
  have e : enter R K b z.control = slot R K b z.control := by simp [enter,live]
  cases b <;>
    simp only [tick,relabel,machine,e,slot,dispatch,Fin.addCases_left,Fin.addCases_right,
      live,Bool.false_eq_true,if_false,retarget]

def branch : Routine where
  n := size R K
  runOn := machine R K
  exit := exit R K
  readFlag q := q.val == 1
  live := by simp [machine,route,R.live,dispatch]
  final b := by simp [machine,exit,dispatch]
  decode b := by cases b <;> rfl

theorem handoff (b : Bool) :
    route R K (R.exit b) = enter R K b (K b).runOn.start := by
  simp [route,enter,R.final,(K b).live]
  exact congrArg (fun x => slot R K x (K x).runOn.start) (R.decode b)

theorem finish (b f : Bool) :
    enter R K b ((K b).exit f) = exit R K f := by
  simp [enter,(K b).final,(K b).decode]

end Control
open Control


/-- A silent call that may reposition the input cursor while returning
the work head to the rightmost marker in its interval. -/
def CursorExec {w : List Bool} (i j : Position w) (lo home : Nat) (R : Routine)
    (t u : Tape) (f : Bool) : Prop :=
  Silent R.runOn lo home (cell i R.runOn.start home t) (cell j (R.exit f) home u)

/-- A silent register call preserves the input position. -/
def Exec {w : List Bool} (i : Position w) (lo home : Nat) (R : Routine)
    (t u : Tape) (f : Bool) : Prop := CursorExec i i lo home R t u f

variable {w : List Bool} {i : Position w} {lo home : Nat} {t u v : Tape}
  {R : Routine} {b f : Bool}

/-- The chosen continuation starts on the tape left by the test.
Only the result of that continuation reaches the caller. -/
theorem Exec.branching (K : Bool → Routine) (test : Exec i lo home R t u b)
    (arm : Exec i lo home (K b) u v f) : Exec i lo home (branch R K) t v f := by
  have a := Silent.transfer test (test_sim R K) (by
    intro e
    exact R.distinct b (congrArg Internal.control e))
  have z := Silent.transfer arm (arm_sim R K b) (by
    intro e
    exact (K b).distinct f (congrArg Internal.control e))
  have first : Silent (Control.machine R K) lo home
      (cell i (route R K R.runOn.start) home t)
      (cell i (route R K (R.exit b)) home u) := a
  have last : Silent (Control.machine R K) lo home
      (cell i (enter R K b (K b).runOn.start) home u)
      (cell i (enter R K b ((K b).exit f)) home v) := z
  rw [handoff] at first
  rw [finish] at last
  exact first.trans last

theorem CursorExec.run {dest : Position w} (h : CursorExec i dest lo home R t u f)
    {n : Nat} {M : Transducer n 1} {g : Fin R.n → Fin n}
    (sim : M.Simulates R.runOn g) {s : Nat}
    (start : M.run w s = cell i (g R.runOn.start) home t) :
    ∃ a > s, M.run w a = cell dest (g (R.exit f)) home u ∧
      M.output w a = M.output w s ∧ M.space w a = M.space w s := by
  have z := Silent.transfer h sim (by
    intro e
    exact R.distinct f (congrArg Internal.control e))
  obtain ⟨a,lt,e,o,space⟩ := z.realize (t := s) start
  have bound := M.head_lt w s
  rw [start] at bound
  change home < M.space w s at bound
  have := M.space_mono (w := w) (Nat.le_of_lt lt)
  exact ⟨a,lt,e,o,by omega⟩

theorem Exec.run (h : Exec i lo home R t u f)
    {n : Nat} {M : Transducer n 1} {g : Fin R.n → Fin n}
    (sim : M.Simulates R.runOn g) {s : Nat}
    (start : M.run w s = cell i (g R.runOn.start) home t) :
    ∃ a > s, M.run w a = cell i (g (R.exit f)) home u ∧
      M.output w a = M.output w s ∧ M.space w a = M.space w s :=
  CursorExec.run h sim start

/-- Return a constant bit without touching either head. -/
def pureFlag (f : Bool) : Routine where
  n := 3
  runOn := ⟨0,fun q => q != 0,fun _ _ s => ⟨if f then 2 else 1,.stay,s,.stay,none⟩⟩
  exit b := if b then 2 else 1
  readFlag q := q == 2
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

theorem pure_exec (f : Bool) (bound : lo ≤ home) : Exec i lo home (pureFlag f) t t f := by
  have keep : (fun x => if x = home then t home else t x) = t := by
    funext x
    by_cases h : x = home <;> simp [h]
  refine Silent.step bound (Nat.le_refl _) bound (Nat.le_refl _) ?_
  simp [tick,pureFlag,cell,shift,move]
  exact keep


/-- The selected operation is fixed by the test flag. A skipped
increment returns false, so true means that an increment overflowed. -/
def action (distance : Nat) (zero : Bool) : Routine :=
  if zero then call true distance else pureFlag false

def guarded (testDistance targetDistance : Nat) : Routine :=
  branch (call false testDistance) (action targetDistance)

def effect (c target : Nat) (w : List Bool) (xs ys : List Bool) (t : Tape) :=
  if flag false xs then updated true c target w ys t else t

def carry (xs ys : List Bool) := flag false xs && flag true ys

theorem carry_iff (xs ys : List Bool) :
    carry xs ys = true ↔ value xs = 0 ∧ value ys + 1 = 2^ys.length := by
  simp only [carry,Bool.and_eq_true,zero_iff,overflow_iff]

variable {c r a j h : Nat} {xs ys : List Bool}

theorem slot_call (inc : Bool) (valid : Valid c r w t) (lt : j < h)
    (bound : h < r) (len : ys.length = widthAt c w) (stored : Stores t (offset c j w) ys)
    (low : lo ≤ offset c j w) :
    Exec i lo (offset c h w) (call inc (h-j)) t (updated inc c j w ys t) (flag inc ys) := by
  have d := remote i inc (h-j-1) valid (show j+(h-j-1+1) < r by omega) len stored
  rw [show h-j-1+1 = h-j by omega,show j+(h-j) = h by omega] at d
  exact d.widen low (Nat.le_refl _)

/-- Test a and conditionally increment j. Both are strictly left of h.
The two distances are constants of the program, independent of the word. -/
theorem conditional (i : Position w) (valid : Valid c r w t)
    (atLeft : a < h) (targetLeft : j < h) (bound : h < r)
    (xlen : xs.length = widthAt c w) (ylen : ys.length = widthAt c w)
    (x : Stores t (offset c a w) xs) (y : Stores t (offset c j w) ys) :
    Exec i (min (offset c a w) (offset c j w)) (offset c h w)
      (guarded (h-a) (h-j)) t (effect c j w xs ys t) (carry xs ys) := by
  have test := slot_call (i := i) false valid atLeft bound xlen x
    (Nat.min_le_left _ (offset c j w))
  unfold updated at test
  unfold Stores at x
  rw [test_digits,x] at test
  apply Exec.branching (action (h-j)) test
  unfold effect carry action
  cases e : flag false xs
  · have le : offset c a w ≤ offset c h w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt atLeft)) _
    exact pure_exec false (Nat.le_trans (Nat.min_le_left _ _) le)
  · exact slot_call true valid targetLeft bound ylen y (Nat.min_le_right _ _)

theorem effect_valid (valid : Valid c r w t) (index : j < r)
    (len : ys.length = widthAt c w) :
    Valid c r w (effect c j w xs ys t) := by
  unfold effect
  split
  · exact valid_update true valid index len
  · exact valid

theorem effect_other (ne : a ≠ j) (len : ys.length = widthAt c w)
    {zs : List Bool} (zlen : zs.length = widthAt c w) (z : Stores t (offset c a w) zs) :
    Stores (effect c j w xs ys t) (offset c a w) zs := by
  unfold effect
  split
  · exact other_slot true len ne zlen z
  · exact z


def result (xs ys : List Bool) := if flag false xs then digits true ys else ys

theorem effect_target (y : Stores t (offset c j w) ys) :
    Stores (effect c j w xs ys t) (offset c j w) (result xs ys) := by
  unfold effect result
  split
  · exact stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  · exact y

theorem result_value (xs ys : List Bool) :
    value (result xs ys) + (carry xs ys).toNat * 2^ys.length =
      value ys + (if value xs = 0 then 1 else 0) := by
  unfold result carry
  by_cases e : value xs = 0
  · have f := (zero_iff xs).mpr e
    simp only [f,if_true,Bool.true_and,e]
    exact increment ys
  have f : flag false xs = false := by
    cases h : flag false xs with
    | false => rfl
    | true => exact (e ((zero_iff xs).mp h)).elim
  simp [f,e]

/-- Link any verified call to a preceding machine. Only the first halt
of the preceding machine is used to establish the call's entry. -/
theorem CursorExec.chain_run {dest : Position w} {n : Nat} {M : Transducer n 1} {s : Nat}
    (callProof : CursorExec i dest lo home R t u f) (first : M.FirstHalt w s)
    (input : (M.run w s).input = i) (head : (M.run w s).head = home)
    (tape : (M.run w s).tape = t) :
    let N := M.chain R.runOn
    ∃ v, N.FirstHalt w v ∧ N.run w v = cell dest (rightLabel n (R.exit f)) home u ∧
      N.output w v = M.output w s ∧ N.space w v = M.space w s := by
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left M R.runOn) rfl first s (Nat.le_refl _)
  have entry : (M.chain R.runOn).run w s =
      cell i (rightLabel n R.runOn.start) home t := by
    rw [eq]
    have stopM := first.1
    unfold Halted at stopM
    unfold relabel leftLabel
    rw [if_pos stopM,input,head,tape]
    rfl
  obtain ⟨b,_,last,o,budget⟩ := callProof.run (chain_right M R.runOn) entry
  have halt : (M.chain R.runOn).Halted w b := by
    unfold Halted
    rw [last]
    simp only [chain,cell,rightLabel,Nat.add_sub_cancel_left]
    split
    · omega
    · exact R.final f
  obtain ⟨v,le,firstV⟩ := LengthNavigation.earliest b halt
  obtain ⟨fr,fo⟩ := (M.chain R.runOn).frozen firstV.1 le
  have sv : s ≤ v := by
    apply Nat.le_of_not_gt
    intro lt
    have stuck := ((M.chain R.runOn).frozen firstV.1 (Nat.le_of_lt lt)).1
    have dead := firstV.1
    unfold Halted at dead
    rw [← stuck,entry] at dead
    simp [cell,chain,rightLabel,R.live] at dead
  have mono := (M.chain R.runOn).space_mono (w := w) sv
  have upper := (M.chain R.runOn).space_mono (w := w) le
  exact ⟨v,firstV,fr.symm.trans last,fo.symm.trans (o.trans oe),by omega⟩

theorem Exec.chain_run {n : Nat} {M : Transducer n 1} {s : Nat}
    (callProof : Exec i lo home R t u f) (first : M.FirstHalt w s)
    (input : (M.run w s).input = i) (head : (M.run w s).head = home)
    (tape : (M.run w s).tape = t) :
    let N := M.chain R.runOn
    ∃ v, N.FirstHalt w v ∧ N.run w v = cell i (rightLabel n (R.exit f)) home u ∧
      N.output w v = M.output w s ∧ N.space w v = M.space w s :=
  CursorExec.chain_run callProof first input head tape

/-- On a newly allocated bank all test slots are zero. -/
theorem allocated (c a j h : Nat) (atLeft : a < h) (targetLeft : j < h) (w : List Bool) :
    let R := guarded (h-a) (h-j)
    let M := (build c h).chain R.runOn
    let zeros := List.replicate (widthAt c w) false
    ∃ v, M.FirstHalt w v ∧
      M.run w v = cell (LengthRegister.cursor w w.length (Nat.le_refl _))
        (rightLabel (states c h) (R.exit (flag true zeros))) (offset c h w)
        (updated true c j w zeros (bank c w (h+1))) ∧
      M.output w v = [] ∧ M.space w v ≤ offset c (h+1) w := by
  intro R M zeros
  obtain ⟨s,first,input,head,tape,out,bound⟩ := ready_bank c h w
  have e := conditional (LengthRegister.cursor w w.length (Nat.le_refl _))
    (bank_valid c (h+1) w) atLeft targetLeft (Nat.lt_succ_self _)
    List.length_replicate List.length_replicate (bank_slot c (h+1) w a (by omega))
    (bank_slot c (h+1) w j (by omega))
  have zero (k : Nat) : flag false (List.replicate k false) = true := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,flag,ih]
  simp only [effect,carry,zero,if_true,Bool.true_and] at e
  obtain ⟨v,hv,eq,o,b⟩ := e.chain_run first input head tape
  exact ⟨v,hv,eq,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩

end ATL.Complexity.RegisterBranch
