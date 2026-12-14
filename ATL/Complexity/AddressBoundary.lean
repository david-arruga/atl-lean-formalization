import ATL.Complexity.TimeBoundary

/-! Address equality to four times the successor of the game horizon. -/
namespace ATL.Complexity.AddressBoundary
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop Transfer PreservingAdd
open TimeBoundary (addReference addUnit reference_run unit_run)

variable {c r a j b h : Nat} {w : List Bool} {t : Tape} {xs zs : List Bool}
variable (i : Position w)

/-- The factor is fixed in finite control. No extra register stores it. -/
def scaled : Nat → Nat → Nat → Nat → Routine
  | 0, _, _, dst => call false dst
  | m+1, src, tmp, dst => addUnit dst (addReference src tmp dst (scaled m tmp src dst))

theorem scaled_run (m : Nat) (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (Multiply.cleared c w) zs)
    (fit : m * (value xs + 1) < 2^widthAt c w) :
    Exec i (offset c 0 w) (offset c h w) (scaled m (h-a) (h-j) (h-b)) t t
      (decide (value zs = m * (value xs + 1))) := by
  induction m generalizing a j t zs with
  | zero =>
    have run := slot_call (i := i) false s.valid p.tmpLeft p.home s.tmpWidth s.tmp
      (show offset c 0 w ≤ offset c b w by unfold offset; omega)
    have old : layout (offset c b w) zs t = t := s.tmp
    have flagEq : flag false zs = decide (value zs = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [zero_iff,decide_eq_true_eq]
    unfold updated at run
    rw [test_digits,old,flagEq] at run
    rw [Nat.zero_mul,scaled]
    exact run
  | succ m ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at fit
    rw [scaled,Nat.succ_mul,← Nat.add_assoc]
    apply unit_run i p s fit
    intro u ts mid
    apply reference_run i p mid (by omega)
    intro v ds next
    exact ih ⟨⟨p.distinct.symm,p.target,p.source,p.home⟩,
      p.tmpTarget,p.tmpSource,p.tmpLeft⟩ next (by omega)

open ClaimAddress ClaimInit ClaimGame.Stream

def program (k : Nat) := scaled 4 (4-ClockRound.target k) 1 (4-addressSlot k)

theorem address_test {n a k time addr : Nat} (s : Ready c k w t time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Exec i (offset c 0 w) (offset c 4 w) (program k) t t
      (decide (addr = Circular.width (deadline k w.length))) := by
  obtain ⟨slots,_,ne,lt⟩ := positions k
  obtain ⟨ds,len,clock,val⟩ := s.clock
  obtain ⟨bs,size,addrReg,eq⟩ := s.counters.addressData
  have p : Positions 5 (ClockRound.target k) 3 (addressSlot k) 4 :=
    ⟨⟨by omega,by omega,by decide,by decide⟩,ne,slots.distinct,slots.source⟩
  have data : Triple c 5 (ClockRound.target k) 3 (addressSlot k) w t ds
      (Multiply.cleared c w) bs :=
    ⟨⟨s.counters.valid,len,List.length_replicate,clock,s.counters.scratch⟩,size,addrReg⟩
  have run := scaled_run i 4 p data (by rw [val]; exact (capacity _ _ _ cap).2)
  rw [eq,val] at run
  exact run

theorem chain_test {z n a k time addr start : Nat} {M : Transducer z 1}
    (first : M.FirstHalt w start) (head : (M.run w start).head = offset c 4 w)
    (s : Ready c k w (M.run w start).tape time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let R := program k
    let N := M.chain R.runOn
    ∃ d, N.FirstHalt w d ∧ N.run w d = cell (M.run w start).input
      (rightLabel z (R.exit (decide (addr = Circular.width (deadline k w.length)))))
      (offset c 4 w) (M.run w start).tape ∧
      N.output w d = M.output w start ∧ N.space w d = M.space w start :=
  (address_test (M.run w start).input s cap).chain_run first rfl head rfl

def onBoundary (k : Nat) (hit : Bool) :=
  if hit then TimeBoundary.finishSlice k else pureFlag false

/-- Invoke after the last cell at a valid time and address. -/
def nextPair (k : Nat) :=
  Control.branch (ClaimAdvance.program k .address) (fun _ =>
    Control.branch (program k) (onBoundary k))

def nextTime (H time addr : Nat) :=
  if addr+1 = Circular.width H then time+1 else time

def nextAddress (H addr : Nat) :=
  if addr+1 = Circular.width H then 0 else addr+1

theorem next_pair {n a k time addr : Nat} (s : Ready c k w t time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (ht : time ≤ deadline k w.length) (ha : addr < Circular.width (deadline k w.length)) :
    let H := deadline k w.length
    ∃ u, Exec i (offset c 0 w) (offset c 4 w) (nextPair k) t u
      (decide (addr+1 = Circular.width H ∧ time = H)) ∧
      Ready c k w u (nextTime H time addr) (nextAddress H addr) := by
  intro H
  obtain ⟨v,inc,ok⟩ := ClaimAdvance.advance .address i s cap ha
  have mid : Ready c k w v time (addr+1) := ok.1
  have test := address_test i mid cap
  by_cases hit : addr+1 = Circular.width (deadline k w.length)
  · rw [hit] at mid
    obtain ⟨u,roll,data⟩ := TimeBoundary.finish_slice i mid cap ht
    simp only [H,nextTime,nextAddress,hit,if_true,true_and] at test ⊢
    refine ⟨u,?_,data⟩
    unfold nextPair
    apply Exec.branching _ inc
    exact Exec.branching _ test roll
  · simp only [H,nextTime,nextAddress,hit,if_false,false_and,decide_false] at test ⊢
    refine ⟨v,?_,mid⟩
    unfold nextPair
    apply Exec.branching _ inc
    exact Exec.branching _ test (pure_exec false (by unfold offset; omega))

/-- Consecutive pairs have consecutive block numbers, including
the final transition to the first excluded time and address zero. -/
theorem consecutive (H time addr : Nat) :
    Circular.width H * nextTime H time addr + nextAddress H addr =
    Circular.width H * time + addr + 1 := by
  unfold nextTime nextAddress
  split
  · rw [Nat.mul_succ]; omega
  · omega

theorem chain_pair {z n a k time addr start : Nat} {M : Transducer z 1}
    (first : M.FirstHalt w start) (head : (M.run w start).head = offset c 4 w)
    (s : Ready c k w (M.run w start).tape time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (ht : time ≤ deadline k w.length) (ha : addr < Circular.width (deadline k w.length)) :
    let H := deadline k w.length
    let R := nextPair k
    let N := M.chain R.runOn
    ∃ d u, N.FirstHalt w d ∧ N.run w d = cell (M.run w start).input
      (rightLabel z (R.exit (decide (addr+1 = Circular.width H ∧ time = H))))
      (offset c 4 w) u ∧ Ready c k w u (nextTime H time addr) (nextAddress H addr) ∧
      N.output w d = M.output w start ∧ N.space w d = M.space w start := by
  obtain ⟨u,run,ok⟩ := next_pair (M.run w start).input s cap ht ha
  obtain ⟨d,hd,eq,out,space⟩ := run.chain_run first rfl head rfl
  exact ⟨d,u,hd,eq,ok,out,space⟩

end ATL.Complexity.AddressBoundary
