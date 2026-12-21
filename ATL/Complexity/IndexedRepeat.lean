import ATL.Complexity.PairLimit
import ATL.Complexity.QuadraticRepeat

/-! Emit a fixed word once per group before or after a live index.
The reverse scan skips the current group, including when it is last. -/
namespace ATL.Complexity.IndexedRepeat
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame ClaimGame.Stream Encoding StateCount OutputLoop LiveTarget HardAtomPrint
open PairLimit QuadraticOutput
variable {k c j : Nat} {w ds : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "L" => offset c 3 w
local notation "J" => offset c 5 w

def prior (k : Nat) (ys : Word) :=
  Control.branch (indexed k 1 0) (fun _ =>
    RegisterLoop.untilTrue (repeatBody (InputLookup.step 2) ys))

theorem prior_run (bank : Bank c k w t j) (ys : Word) :
    Call I J (prior k ys) t t true ((List.replicate j ys).flatten) := by
  obtain ⟨xs,sz,_,eq⟩ := bank.address
  have fit := BinaryCounter.fits xs
  rw [sz,eq] at fit
  have len : (Multiply.cleared c w).length = W := List.length_replicate
  obtain ⟨us,f,s,v,run⟩ := indexed_run bank len 1 0
    (by simpa only [Multiply.cleared,Transfer.zeros,Nat.zero_add,Nat.one_mul,Nat.add_zero] using fit)
  rw [bank.ready.counters.scratch] at run
  simp only [Multiply.cleared,Transfer.zeros,Nat.zero_add,Nat.one_mul,Nat.add_zero] at v
  have valid := bank.valid.replace ⟨3,by decide⟩ us s
  have stored : Stores (layout L us t) L us := stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have tr := ClaimInit.countdown I (by decide : 3 < 5) (by decide) valid s stored
  rw [RegisterLoop.cleared,RegisterLoop.overwrite _ _ _ _ (s.trans List.length_replicate.symm),
    show layout L (List.replicate W false) t = t from bank.ready.counters.scratch,v] at tr
  exact branch (fun _ => RegisterLoop.untilTrue (repeatBody (InputLookup.step 2) ys))
    (quiet run) (repeat_run ys tr).2

def arm (ys : Word) (stop : Bool) :=
  if stop then PairLimit.reset true else Control.branch (literal ys) (fun _ => pureFlag false)

def step (k : Nat) (ys : Word) :=
  Control.branch (Decrement.dec 2) (fun _ => Control.branch (compareAt k) (arm ys))

theorem descend (bank : Bank c k w t j) (ys : Word) (m : Nat)
    (len : ds.length = W) (eq : value ds = j+m+1) :
    Call I J (RegisterLoop.untilTrue (step k ys)) (layout L ds t) t true
      ((List.replicate m ys).flatten) := by
  induction m generalizing ds
  all_goals
    have valid := bank.valid.replace ⟨3,by decide⟩ ds len
    have stored : Stores (layout L ds t) L ds := stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
    have dec := Decrement.remote_exec I 1 valid (by decide : 3+(1+1)<6) len stored
    obtain ⟨borrow,val⟩ := Decrement.positive ds (by omega)
    rw [borrow,Decrement.changeAt,RegisterLoop.overwrite _ _ _ _
      (Decrement.length_pred ds).symm] at dec
    have sz := (Decrement.length_pred ds).trans len
    have test := compareStored bank sz
  case zero =>
    rw [decide_eq_true (by omega)] at test
    exact last (branch (fun _ => Control.branch (compareAt k) (arm ys)) (quiet dec)
      (branch (arm ys) test (clearStored bank sz true)))
  case succ m ih =>
    rw [decide_eq_false (by omega)] at test
    have emit := branch (fun _ => pureFlag false) (literal_run I J (layout L (Decrement.predBits ds) t) ys)
      (quiet (pure_exec false (Nat.le_refl J)))
    rw [List.append_nil] at emit
    have one : Call I J (step k ys) (layout L ds t) (layout L (Decrement.predBits ds) t)
        false ys := branch (fun _ => Control.branch (compareAt k) (arm ys)) (quiet dec)
          (branch (arm ys) test emit)
    rw [List.replicate_succ,List.flatten_cons]
    exact more one (ih sz (by omega))

def later (k : Nat) (p : Quadratic) (ys : Word) :=
  Control.branch (p.code k).farther (fun _ => RegisterLoop.untilTrue (step k ys))

theorem later_run (bank : Bank c k w t j) (p : Quadratic) (ys : Word)
    (lt : j < p.eval D) (fit : p.eval D < 2^W) :
    Call I J (later k p ys) t t true ((List.replicate (p.eval D-j-1) ys).flatten) := by
  obtain ⟨xs,len,val,run⟩ := p.load I bank.ready fit
  have start := farther (bank.valid.neighbours 4 (by decide))
    ((bank.valid.replace ⟨3,by decide⟩ xs len).neighbours 4 (by decide)) (quiet run)
  exact branch (fun _ => RegisterLoop.untilTrue (step k ys)) start
    (descend bank ys _ len (by omega))

end ATL.Complexity.IndexedRepeat
