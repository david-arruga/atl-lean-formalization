import ATL.Complexity.UnaryOutput

/-! Compute the unary state header using the existing five-slot bank. -/
namespace ATL.Complexity.StateCount
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame ClaimGame.Stream ClaimAddress Encoding
open Multiply (cleared)

def slope (n a : Nat) := 4 * (cellCount n a + tripleCount n a)
def base (n a : Nat) := 4 * cellCount n a
def factor (n a H : Nat) := slope n a * H + base n a

theorem count_eq (n a H : Nat) :
    stateCount n a H = factor n a H + 3 + factor n a H * H := by
  unfold stateCount claims challenges Circular.width factor slope base
  generalize cellCount n a = C
  generalize tripleCount n a = D
  grind

theorem bounds {n a H B : Nat} (cap : ceiling n a H < B) :
    factor n a H < B ∧ factor n a H + 3 < B ∧
    factor n a H + 3 + factor n a H * H < B := by
  unfold ceiling at cap
  rw [count_eq] at cap
  omega

/-- Add a fixed number of copies of a register and a fixed constant.
The recursion is on machine parameters only. -/
def affine (src dst tmp : Nat) : Nat → Nat → Routine
  | 0, 0 => pureFlag true
  | 0, b+1 => Control.branch (affine src dst tmp 0 b) (fun _ => call true dst)
  | a+1, b => Control.branch (affine src dst tmp a b)
      (fun _ => PreservingAdd.program src dst tmp)

variable {c x y z : Nat} {w : Word} {t u : Tape} {xs ys : List Bool}

abbrev Data (c x y z : Nat) (w : Word) (t : Tape) (xs ys : Word) :=
  PreservingAdd.Triple c 5 x y z w t xs ys (cleared c w)

abbrev Run (c : Nat) {w : Word} (i : Position w) (R : Routine) (t u : Tape) (f : Bool) :=
  Exec i (offset c 0 w) (offset c 4 w) R t u f

theorem affine_at {r home : Nat} (i : Position w) (p : PreservingAdd.Positions r x y z home)
    (s : PreservingAdd.Triple c r x y z w t xs ys (cleared c w)) (a b : Nat)
    (fit : value ys + a * value xs + b < 2^widthAt c w) :
    ∃ u ds f, Exec i (offset c 0 w) (offset c home w) (affine (home-x) (home-y) (home-z) a b) t u f ∧
      PreservingAdd.Triple c r x y z w u xs ds (cleared c w) ∧ value ds = value ys + a * value xs + b ∧
      Transfer.Unchanged c y y w t u := by
  induction a with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at fit ⊢
    induction b with
    | zero =>
      rw [affine]
      exact ⟨t,ys,true,pure_exec true (by unfold offset; omega),s,rfl,fun _ _ _ => rfl⟩
    | succ b ih =>
      obtain ⟨v,ds,f,run,d,val,frame⟩ := ih (by omega)
      have ok : flag true ds = false := by
        cases e : flag true ds with
        | false => rfl
        | true =>
          have bad := (overflow_iff ds).mp e
          rw [d.targetWidth] at bad
          omega
      have inc := slot_call (i := i) true d.valid p.target p.home d.targetWidth d.target
        (show offset c 0 w ≤ offset c y w by unfold offset; omega)
      rw [ok] at inc
      have step : Transfer.Unchanged c y y w v (updated true c y w ds v) := by
        intro j away _
        exact Transfer.outside_write d.target (width true ds) (by rwa [d.targetWidth])
      rw [affine]
      refine ⟨_,digits true ds,false,Exec.branching (fun _ => call true (home-y)) run inc,
        ⟨⟨valid_update true d.valid (Nat.lt_trans p.target p.home) d.targetWidth,
        d.sourceWidth,(width true ds).trans d.targetWidth,
        step.other p.distinct p.distinct d.sourceWidth d.source,
        stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)⟩,d.tmpWidth,
        step.other p.tmpTarget p.tmpTarget d.tmpWidth d.tmp⟩,?_,
        fun j h g => (step j h g).trans (frame j h g)⟩
      rw [succ_of_no_overflow ds ok,val,Nat.add_assoc]
  | succ a ih =>
    rw [Nat.succ_mul] at fit ⊢
    obtain ⟨v,ds,f,run,d,val,frame⟩ := ih (by omega)
    obtain ⟨u,es,add,e,eq,last⟩ := PreservingAdd.exact_sum i p d (by omega)
    rw [affine]
    exact ⟨u,es,true,Exec.branching (fun _ => PreservingAdd.program (home-x) (home-y) (home-z))
      run (Silent.widen add (by unfold PreservingAdd.leftEnd Transfer.low offset; omega)
        (Nat.le_refl _)),e,by omega,fun j h g => (last j h g).trans (frame j h g)⟩

theorem affine_run (i : Position w) (p : PreservingAdd.Positions 5 x y z 4)
    (s : Data c x y z w t xs ys) (a b : Nat)
    (fit : value ys + a * value xs + b < 2^widthAt c w) :
    ∃ u ds f, Run c i (affine (4-x) (4-y) (4-z) a b) t u f ∧
      Data c x y z w u xs ds ∧ value ds = value ys + a * value xs + b ∧
      Transfer.Unchanged c y y w t u := by
  exact affine_at i p s a b fit

theorem placement (k : Nat) :
    PreservingAdd.Positions 5 (ClockRound.target k) (timeSlot k) (addressSlot k) 4 ∧
    PreservingAdd.Positions 5 (timeSlot k) 3 (addressSlot k) 4 ∧
    Multiply.Positions 5 (timeSlot k) (ClockRound.target k) 3 (addressSlot k) 4 := by
  obtain ⟨p,h,g,b⟩ := positions k
  exact ⟨⟨⟨h.symm,by omega,p.tmpLeft,p.home⟩,g,p.tmpSource.symm,p.source⟩,
    ⟨⟨p.tmpTarget,p.tmpLeft,p.target,p.home⟩,p.tmpSource.symm,p.distinct,p.source⟩,
    ⟨⟨⟨by omega,by omega,p.target,p.home⟩,g,p.distinct,p.source⟩,
      p.tmpLeft,h,p.tmpTarget,p.tmpSource⟩⟩

def prepare (n a k : Nat) := affine (4-ClockRound.target k) (4-timeSlot k)
  (4-addressSlot k) (slope n a) (base n a)

def seed (k : Nat) := affine (4-timeSlot k) 1 (4-addressSlot k) 1 3

def finish (k : Nat) := Multiply.program (4-timeSlot k) (4-ClockRound.target k)
  1 (4-addressSlot k)

def program (n a k : Nat) := Control.branch (prepare n a k) (fun _ =>
  Control.branch (seed k) (fun _ => finish k))

variable {n a k : Nat}

private theorem zero_slot (h : ∃ ds, ds.length = widthAt c w ∧
    Stores t (offset c x w) ds ∧ value ds = 0) :
    Stores t (offset c x w) (cleared c w) := by
  obtain ⟨ds,len,stored,val⟩ := h
  have eq := RegisterLoop.zero_digits ds val
  rw [len] at eq
  rwa [show cleared c w = ds from eq.symm]

/-- The same bank also evaluates header sizes for other encodings.
The parameters are fixed in the finite control. -/
structure Quadratic where
  linear : Nat
  constant : Nat
  bias : Nat

def Quadratic.eval (P : Quadratic) (H : Nat) :=
  let v := P.linear * H + P.constant
  v + P.bias + v * H

def Quadratic.init (P : Quadratic) (k : Nat) :=
  affine (4-timeSlot k) 1 (4-addressSlot k) 1 P.bias

def Quadratic.code (P : Quadratic) (k : Nat) :=
  Control.branch (affine (4-ClockRound.target k) (4-timeSlot k)
    (4-addressSlot k) P.linear P.constant) (fun _ =>
      Control.branch (P.init k) (fun _ => finish k))

/-- The time slot holds the multiplier, the address slot is temporary,
and the deadline stays in its original slot throughout. -/
theorem Quadratic.load (P : Quadratic) (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (big : P.eval (deadline k w.length) < 2^widthAt c w) :
    ∃ ds, ds.length = widthAt c w ∧ value ds = P.eval (deadline k w.length) ∧
      Run c i (P.code k) t (layout (offset c 3 w) ds t) true := by
  unfold Quadratic.eval at big ⊢
  dsimp only at big ⊢
  obtain ⟨p,q,r⟩ := placement k
  obtain ⟨hs,len,clock,hval⟩ := s.clock
  have time := zero_slot s.counters.timeData
  have addr := zero_slot s.counters.addressData
  have zlen : (cleared c w).length = widthAt c w := List.length_replicate
  have zero : value (cleared c w) = 0 := Transfer.zeros _
  have start : Data c (ClockRound.target k) (timeSlot k) (addressSlot k) w t
      hs (cleared c w) :=
    ⟨⟨s.counters.valid,len,zlen,clock,time⟩,zlen,addr⟩
  obtain ⟨v,ms,f,one,d,mval,F⟩ := affine_run i p start P.linear P.constant
    (by rw [zero,Nat.zero_add,hval]; omega)
  rw [zero,Nat.zero_add,hval] at mval
  have next : Data c (timeSlot k) 3 (addressSlot k) w v ms (cleared c w) :=
    ⟨⟨d.valid,d.targetWidth,zlen,d.target,
      F.other q.distinct.symm q.distinct.symm zlen s.counters.scratch⟩,zlen,d.tmp⟩
  obtain ⟨u,bs,g,two,e,bval,G⟩ := affine_run i q next 1 P.bias
    (by rw [zero,Nat.zero_add,Nat.one_mul,mval]; omega)
  rw [zero,Nat.zero_add,Nat.one_mul,mval] at bval
  have last : Multiply.State c 5 (timeSlot k) (ClockRound.target k) 3 (addressSlot k)
      w u ms hs bs :=
    ⟨⟨⟨e.valid,len,e.targetWidth,G.other r.distinct r.distinct len d.source,e.target⟩,
      zlen,e.tmp⟩,e.sourceWidth,e.source⟩
  obtain ⟨l,ds,three,result,val,L⟩ := Multiply.exact_accumulate i r last
    (by rw [bval,mval,hval]; exact big)
  rw [bval,mval,hval] at val
  have size := result.add.targetWidth
  have eq : l = layout (offset c 3 w) ds t := by
    funext j
    by_cases out : Transfer.Outside (offset c 3 w) (widthAt c w) j
    · rw [Transfer.outside_write s.counters.scratch (size.trans zlen.symm) (by rwa [zlen])]
      by_cases away : Transfer.Outside (offset c (timeSlot k) w) (widthAt c w) j
      · exact (L j away out).trans ((G j out out).trans (F j away away))
      · exact PreservingAdd.agree_digits time result.counter (by rwa [zlen])
    · exact PreservingAdd.agree_digits (stores_of_agreement _ _ _ t (fun _ _ _ => rfl))
        result.add.target (by rwa [size])
  rw [eq] at three
  refine ⟨ds,size,val,Exec.branching (fun _ => Control.branch (P.init k)
    (fun _ => finish k)) one (Exec.branching (fun _ => finish k) two ?_)⟩
  exact Silent.widen three (by unfold Multiply.low PreservingAdd.leftEnd Transfer.low offset; omega)
    (Nat.le_refl _)

theorem load (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    ∃ ds, ds.length = widthAt c w ∧ value ds = stateCount n a (deadline k w.length) ∧
      Run c i (program n a k) t (layout (offset c 3 w) ds t) true := by
  rw [count_eq]
  exact Quadratic.load ⟨slope n a,base n a,3⟩ i s (bounds cap).2.2

def machine (n a c k : Nat) :=
  ((FixedOutput.beginFrame c k).chain (program n a k).runOn).chain (UnaryOutput.machine 1)

/-- One machine for all inputs. At its first halt the three headers are
complete and the tape and peak space match the original initialization. -/
theorem first_three (D : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let I := ClaimInit.machine c k
      let N := machine n a c k
      let Q := stateCount n a (deadline k w.length)
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      ∃ v d, I.FirstHalt w v ∧ v+5 < d ∧ N.FirstHalt w d ∧
        N.output w d = (streamedWord D k w).take (5+(Q+1)) ∧
        (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
        (N.run w d).tape = (I.run w v).tape ∧
        ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
        N.space w d = I.space w v ∧
        N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := FixedOutput.first_headers D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,hv,hb,out,pos,head,tape,ready,space,bound⟩ := all w
  rw [FixedOutput.stream_prefix] at out
  obtain ⟨ds,len,val,run⟩ := load 0 ready cap
  obtain ⟨b,first,eq,o,budget⟩ := Exec.chain_run run hb pos head rfl
  obtain ⟨d,lt,halt,cursor,home,same,done,word,peak⟩ :=
    UnaryOutput.state_header D first (by rw [eq]; rfl) ready (o.trans out)
      len val (by rw [eq]; rfl)
  have later : v+5 ≤ b := by
    apply Nat.le_of_not_gt
    intro early
    have left := (Simulates.prefix (chain_left (FixedOutput.beginFrame c k)
      (program n a k).runOn) rfl hb b (Nat.le_of_lt early)).1
    have bad := first.1
    unfold Halted at bad
    rw [left] at bad
    have live := hb.2 b early
    unfold Halted at live
    simp [relabel,leftLabel,chain,live] at bad
  exact ⟨cap,v,d,hv,Nat.lt_of_le_of_lt later lt,halt,word,
    cursor.trans (by rw [eq]; rfl),home,same.trans tape,done,
    peak.trans (budget.trans space),Nat.le_trans (Nat.le_of_eq (peak.trans budget)) bound⟩

end ATL.Complexity.StateCount
