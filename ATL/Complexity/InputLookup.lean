import ATL.Complexity.ClockRound

/-! Indexed input lookup for time-zero claims. The index is consumed. -/
namespace ATL.Complexity.InputLookup
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch

def symbol : InputSymbol → Option Bool
  | .bit b => some b
  | _ => none

def code : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def decode (q : Nat) : Option Bool :=
  if q = 7 then some false else if q = 8 then some true else none

namespace Scan
variable (R : Routine)

def localState (q : Fin 9) : Fin (9+R.n) := Fin.castAdd R.n q

def rewind (b : Option Bool) := localState R ⟨3+(code b).val,by omega⟩
def result (b : Option Bool) := localState R ⟨6+(code b).val,by omega⟩

theorem decoded (b : Option Bool) : decode (result R b).val = b := by
  match b with
  | none | some false | some true => rfl

def route (q : Fin R.n) : Fin (9+R.n) :=
  if R.runOn.halt q then localState R (if R.readFlag q then 1 else 0)
  else rightLabel 9 q

/-- Each countdown step moves right, including the final test at zero.
The right marker clamps arbitrarily large requests. -/
def control : Transducer (9+R.n) 1 where
  start := rightLabel 9 R.runOn.start
  halt q := decide (6 ≤ q.val ∧ q.val < 9)
  transition q a s :=
    if h : q.val < 9 then
      if q.val < 2 then
        ⟨if q.val = 0 then rightLabel 9 R.runOn.start else localState R 2,.right,s,.stay,none⟩
      else if q.val = 2 then ⟨rewind R (symbol a),.stay,s,.stay,none⟩
      else if a = .left then ⟨localState R ⟨min (q.val+3) 8,by omega⟩,.stay,s,.stay,none⟩
      else ⟨q,.left,s,.stay,none⟩
    else retarget (route R) (R.runOn.transition ⟨q.val-9,by omega⟩ a s)

theorem simulation : (control R).Simulates R.runOn (route R) := by
  intro w z live
  have lab : route R z.control = rightLabel 9 z.control := by simp [route,live]
  have low : ¬ 9+z.control.val < 9 := by omega
  have dead : decide (6 ≤ 9+z.control.val ∧ 9+z.control.val < 9) = false := by simp [low]
  simp only [tick,relabel,control,lab,rightLabel,dead,Bool.false_eq_true,if_false,
    dif_neg low,Nat.add_sub_cancel_left,live,retarget]

variable {w : List Bool} {i : Position w} {lo home : Nat} {t u : Tape}

theorem invoke {b : Bool} (h : Exec i lo home R t u b) :
    Silent (control R) lo home (cell i (control R).start home t)
      (cell (shift i .right) (if b then localState R 2 else (control R).start) home u) := by
  have a := Silent.transfer h (simulation R) (by
    intro e
    exact R.distinct b (congrArg Internal.control e))
  have start : route R R.runOn.start = (control R).start := by simp [route,R.live,control]
  have finish : route R (R.exit b) = localState R (if b then 1 else 0) := by
    simp [route,R.final,R.decode]
  simp only [relabel,cell,start,finish] at a
  have keep : (fun x => if x = home then u home else u x) = u := by
    funext x; by_cases h : x = home <;> simp [h]
  have le : lo ≤ home := by
    obtain ⟨_,_,bound,_⟩ := Silent.execution a
    exact (bound 0 (Nat.zero_le _)).1
  apply a.trans
  refine .step le (Nat.le_refl _) le (Nat.le_refl _) ?_
  cases b <;> simp [tick,cell,control,localState,move,keep]
  · exact fun h => (h rfl).elim
  · exact fun h => (Nat.one_ne_zero (congrArg Fin.val h)).elim

theorem back (i : Position w) (t : Tape) (b : Option Bool) (le : lo ≤ home) :
    Silent (control R) lo home (cell i (rewind R b) home t)
      (cell 0 (result R b) home t) := by
  have keep : (fun x => if x = home then t home else t x) = t := by
    funext x; by_cases h : x = home <;> simp [h]
  induction n : i.val generalizing i with
  | zero =>
    rw [show i = 0 from Fin.ext n]
    refine .step le (Nat.le_refl _) le (Nat.le_refl _) ?_
    have small := (code b).isLt
    simp [tick,cell,control,rewind,result,localState,move,shift,keep,
      show ¬ 3+(code b).val < 2 by omega,show 3+(code b).val ≠ 2 by omega,
      show ¬ 6 ≤ 3+(code b).val by omega,show 3+(code b).val < 9 by omega,
      show min (3+(code b).val+3) 8 = 6+(code b).val by omega]
  | succ n ih =>
    have ne : Transducer.read w i ≠ .left := by
      unfold Transducer.read
      rw [if_neg (by omega)]
      cases w[i.val-1]? <;> simp
    apply Silent.trans _ (ih (shift i .left) (by simp [shift,n]))
    refine .step le (Nat.le_refl _) le (Nat.le_refl _) ?_
    simp [tick,cell,control,rewind,localState,move,keep,ne,
      show ¬ 3+(code b).val < 2 by omega,show 3+(code b).val ≠ 2 by omega,
      show ¬ 6 ≤ 3+(code b).val by omega,show 3+(code b).val < 9 by omega]

theorem sample (i : Position w) (t : Tape) (le : lo ≤ home) :
    Silent (control R) lo home (cell i (localState R 2) home t)
      (cell 0 (result R (symbol (Transducer.read w i))) home t) := by
  have keep : (fun x => if x = home then t home else t x) = t := by
    funext x; by_cases h : x = home <;> simp [h]
  apply Silent.trans _ (back R i t _ le)
  refine .step le (Nat.le_refl _) le (Nat.le_refl _) ?_
  simp [tick,cell,control,localState,move,shift,keep]

theorem index (i : Position w) :
    symbol (Transducer.read w (shift i .right)) = w[i.val]? := by
  by_cases h : i.val < w.length
  · have eq : shift i .right = (⟨i.val+1,by omega⟩ : Position w) :=
      Fin.ext (Nat.min_eq_left (by omega))
    rw [eq,read_bit w _ h,List.getElem?_eq_getElem h]
    rfl
  · have eq : shift i .right = (⟨w.length+1,by omega⟩ : Position w) :=
      Fin.ext (Nat.min_eq_right (by omega))
    rw [eq,read_right,List.getElem?_eq_none (by omega)]
    rfl

theorem advance_index (i : Position w) (v : Nat) :
    w[(shift i .right).val+v]? = w[i.val+(v+1)]? := by
  simp only [shift]
  by_cases h : i.val ≤ w.length
  · rw [Nat.min_eq_left (by omega),show i.val+1+v = i.val+(v+1) by omega]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Scan

def arm (d : Nat) (zero : Bool) := if zero then pureFlag true else Decrement.dec d
def step (d : Nat) := Control.branch (call false d) (arm d)
def machine (d : Nat) := Scan.control (step d)

variable {c r j h : Nat} {w : List Bool} {t : Tape} {xs : List Bool}

/-- The whole index is consumed even when the head has already reached
the right marker. This gives a uniform zero postcondition. -/
theorem lookup (i : Position w) (left : j < h) (bound : h < r)
    (valid : Valid c r w t) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    let R := step (h-j)
    ∃ u, Silent (Scan.control R) (offset c j w) (offset c h w)
        (cell i (Scan.control R).start (offset c h w) t)
        (cell 0 (Scan.result R w[i.val+value xs]?) (offset c h w) u) ∧
      Valid c r w u ∧ Stores u (offset c j w) (Multiply.cleared c w) ∧
      Transfer.Unchanged c j j w t u := by
  intro R
  have mono : offset c j w ≤ offset c h w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt left)) _
  induction n : value xs generalizing i xs t
  all_goals
    have test := slot_call (i := i) false valid left bound len stored (Nat.le_refl _)
    have eq : layout (offset c j w) xs t = t := stored
    unfold updated at test
    rw [test_digits,eq] at test
  case zero =>
    rw [(zero_iff xs).mpr n] at test
    have run : Exec i (offset c j w) (offset c h w) R t t true :=
      Exec.branching (arm (h-j)) test (pure_exec true mono)
    have last := Scan.sample R (shift i .right) t mono
    rw [Scan.index] at last
    have zero : xs = Multiply.cleared c w :=
      PreservingAdd.unique_bits (len.trans List.length_replicate.symm)
        (n.trans (Transfer.zeros _).symm)
    exact ⟨t,(Scan.invoke R run).trans last,valid,zero ▸ stored,fun _ _ _ => rfl⟩
  case succ v ih =>
    have pos : 0 < value xs := by omega
    have ne : flag false xs = false := by
      cases f : flag false xs with
      | false => rfl
      | true => have := (zero_iff _).mp f; omega
    rw [ne] at test
    have dec := Decrement.remote_exec i (h-j-1) valid (show j+(h-j-1+1) < r by omega) len stored
    obtain ⟨borrow,val⟩ := Decrement.positive xs pos
    rw [show h-j-1+1 = h-j by omega,show j+(h-j) = h by omega,borrow] at dec
    have run := Exec.branching (arm (h-j)) test dec
    have sz := (Decrement.length_pred xs).trans len
    obtain ⟨u,tail,ok,clear,frame⟩ := ih (shift i .right)
      (Decrement.valid_after valid (Nat.lt_trans left bound) len) sz
      Decrement.target (by omega)
    rw [Scan.advance_index] at tail
    refine ⟨u,(Scan.invoke R run).trans tail,ok,clear,?_⟩
    intro x a b
    exact (frame x a b).trans (Transfer.outside_write stored (Decrement.length_pred xs)
      (by rwa [len]))

/-- View one chosen exit as success for the existing two-label linking
lemma. The underlying machine and its three reachable exits are unchanged. -/
private def view (R : Routine) (b : Option Bool) : Routine where
  n := 9+R.n
  runOn := Scan.control R
  exit f := Scan.result R (if f then b else if b.isSome then none else some false)
  readFlag q := decide (q.val = (Scan.result R b).val)
  live := by simp [Scan.control,rightLabel]
  final f := by
    simp [Scan.control,Scan.result,Scan.localState]
    omega
  decode f := by
    match b, f with
    | none, false | some false, false | some true, false => rfl
    | _, true => simp

theorem chain_lookup {n s : Nat} {M : Transducer n 1}
    (first : M.FirstHalt w s) (input : (M.run w s).input = 0)
    (head : (M.run w s).head = offset c h w)
    (left : j < h) (bound : h < r)
    (valid : Valid c r w (M.run w s).tape) (len : xs.length = widthAt c w)
    (stored : Stores (M.run w s).tape (offset c j w) xs) :
    let N := M.chain (machine (h-j))
    ∃ v u, N.FirstHalt w v ∧
      N.run w v = cell 0 (rightLabel n (Scan.result (step (h-j)) w[value xs]?))
        (offset c h w) u ∧
      Valid c r w u ∧ Stores u (offset c j w) (Multiply.cleared c w) ∧
      Transfer.Unchanged c j j w (M.run w s).tape u ∧
      N.output w v = M.output w s ∧ N.space w v = M.space w s := by
  obtain ⟨u,run,ok,clear,frame⟩ := lookup 0 left bound valid len stored
  rw [Fin.val_zero,Nat.zero_add] at run
  have exec : Exec (0 : Position w) (offset c j w) (offset c h w)
      (view (step (h-j)) w[value xs]?) (M.run w s).tape u true := run
  obtain ⟨v,hv,eq,out,space⟩ := exec.chain_run first input head rfl
  exact ⟨v,u,hv,eq,ok,clear,frame,out,space⟩

open ClaimGame ClaimGame.Stream

/-- Connect the three labels to the stream specification. Slot three
is a disposable index. The deadline and the other slots are preserved. -/
theorem requested {n a k s z : Nat} {M : Transducer z 1}
    (node : Node n a (deadline k w.length))
    (req : request node = some (value xs))
    (first : M.FirstHalt w s) (input : (M.run w s).input = 0)
    (head : (M.run w s).head = offset c 4 w)
    (valid : Valid c 5 w (M.run w s).tape) (len : xs.length = widthAt c w)
    (stored : Stores (M.run w s).tape (offset c 3 w) xs)
    {ds : List Bool} (size : ds.length = widthAt c w)
    (clock : Stores (M.run w s).tape (offset c (ClockRound.target k) w) ds)
    (val : value ds = deadline k w.length) :
    let N := M.chain (machine 1)
    ∃ v u, N.FirstHalt w v ∧
      N.run w v = cell 0 (rightLabel z (Scan.result (step 1) (probe w node)))
        (offset c 4 w) u ∧
      Valid c 5 w u ∧ Stores u (offset c 3 w) (Multiply.cleared c w) ∧
      Stores u (offset c (ClockRound.target k) w) ds ∧ value ds = deadline k w.length ∧
      Transfer.Unchanged c 3 3 w (M.run w s).tape u ∧
      N.output w v = M.output w s ∧ N.space w v = M.space w s := by
  obtain ⟨v,u,hv,eq,ok,clear,frame,out,space⟩ :=
    chain_lookup first input head (by decide : 3 < 4) (by decide) valid len stored
  have ne : ClockRound.target k ≠ 3 := by
    unfold ClockRound.target ClockPower.slot
    split <;> simp <;> split <;> decide
  rw [probe,req]
  exact ⟨v,u,hv,eq,ok,clear,frame.other ne ne size clock,val,frame,out,space⟩

end ATL.Complexity.InputLookup
