import ATL.Complexity.LengthRegister

/-! Run a second finite control directly on the configuration left by the first. -/
namespace ATL.Complexity
namespace Transducer

variable {n m a : Nat} (M : Transducer n a) (N : Transducer m a)

def rightLabel (n : Nat) (q : Fin m) : Fin (n+m) := ⟨n+q.val,by omega⟩

def leftLabel (q : Fin n) : Fin (n+m) :=
  if M.halt q then rightLabel n N.start else ⟨q.val,by omega⟩

def retarget {k : Nat} (f : Fin n → Fin k) (c : Command n a) : Command k a :=
  ⟨f c.target,c.inputMove,c.write,c.workMove,c.emit⟩

/-- Local halts transfer directly to the second start state without
resetting the input head, work head, tape or output. -/
def chain : Transducer (n+m) a where
  start := M.leftLabel N M.start
  halt q := if h : q.val < n then false else N.halt ⟨q.val-n,by omega⟩
  transition q b s :=
    if h : q.val < n then retarget (M.leftLabel N) (M.transition ⟨q.val,h⟩ b s)
    else retarget (rightLabel n) (N.transition ⟨q.val-n,by omega⟩ b s)

theorem chain_left : (M.chain N).Simulates M (M.leftLabel N) := by
  intro v z live
  simp only [tick,relabel,chain,leftLabel,live,Bool.false_eq_true,if_false,
    dif_pos z.control.isLt,retarget]

theorem chain_right : (M.chain N).Simulates N (rightLabel n) := by
  intro v z live
  have h : ¬ n+z.control.val < n := by omega
  simp only [tick,relabel,chain,rightLabel,dif_neg h,Nat.add_sub_cancel_left,
    live,Bool.false_eq_true,if_false,retarget]

variable {M N} {w : List Bool}

/-- Agreement at every time through the first local halt, inclusive. -/
theorem Simulates.prefix {f : Fin n → Fin m} (sim : N.Simulates M f)
    (start : N.start = f M.start) {t : Nat} (ht : M.FirstHalt w t)
    (s : Nat) (le : s ≤ t) :
    N.run w s = relabel f (M.run w s) ∧ N.output w s = M.output w s ∧
    N.space w s = M.space w s := by
  induction s with
  | zero => simp [run,initial,start,relabel,output,space]
  | succ s ih =>
    obtain ⟨e,o,b⟩ := ih (by omega)
    have live : M.halt (M.run w s).control = false := by
      have := ht.2 s le
      simpa [Halted] using this
    have eq : N.run w (s+1) = relabel f (M.run w (s+1)) := by
      rw [run,e,sim _ live,run]
    refine ⟨eq,?_,?_⟩
    · rw [output,output,o,e,sim _ live]
    · rw [space,space,b,eq]; rfl

end Transducer

namespace LengthNavigation
open Transducer LengthRegister BinaryCounter

/-- State 0 crosses the digits and delimiter. State 1 turns on the
following cell. State 2 rewinds and state 3 stops on the marker. -/
def walk : Transducer 4 1 where
  start := 0
  halt q := q == 3
  transition q _ s :=
    if q = 0 then ⟨if s = .blank then 1 else 0,.stay,s,.right,none⟩
    else if q = 1 then ⟨2,.stay,s,.left,none⟩
    else match s with
      | .work _ => ⟨3,.stay,s,.stay,none⟩
      | _ => ⟨2,.stay,s,.left,none⟩

variable {w : List Bool} (i : Position w)

def point (q : Fin 4) (j : Nat) (t : Tape) : Internal 4 1 w := ⟨q,i,j,t⟩

private theorem step_at (q : Fin 4) (j : Nat) (t : Tape) (s : Symbol 1)
    (live : walk.halt q = false) (e : t j = s) :
    walk.tick (point i q j t) =
      let c := walk.transition q (read w i) s
      (point i c.target (move j c.workMove) t,none) := by
  have eq : (fun k => if k = j then s else t k) = t := by
    funext k
    by_cases h : k = j <;> simp [h,e]
  simp only [tick,point,live,Bool.false_eq_true,if_false,e]
  simp only [walk]
  split
  · simp only [eq,shift]
  split
  · simp only [eq,shift]
  cases s <;> simp only [eq,shift]


private theorem cross_body (bs : List Bool) (t : Tape) (j r : Nat)
    (bound : j + bs.length + 1 = r) :
    Silent walk 0 r (point i 0 j (body j bs t)) (point i 1 r (body j bs t)) ∧
    Silent walk 0 r (point i 2 (r-1) (body j bs t)) (point i 2 (j-1) (body j bs t)) := by
  induction bs generalizing j t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at bound
    subst r
    have e : body j [] t j = .blank := by simp [body,put]
    rw [Nat.add_sub_cancel]
    constructor
    · exact .step (Nat.zero_le _) (Nat.le_succ _) (Nat.zero_le _) (Nat.le_refl _)
        (by rw [step_at i _ _ _ _ (by decide) e]; rfl)
    · exact .step (Nat.zero_le _) (Nat.le_succ _) (Nat.zero_le _)
        (show j-1 ≤ j+1 by omega) (by rw [step_at i _ _ _ _ (by decide) e]; rfl)
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    obtain ⟨there,back⟩ := ih (put t j (.input b)) (j+1) (by omega)
    rw [Nat.add_sub_cancel] at back
    have e : body (j+1) bs (put t j (.input b)) j = .input b := by
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    rw [body]
    constructor
    · refine Silent.trans ?_ there
      exact .step (Nat.zero_le _) (show j ≤ r by omega) (Nat.zero_le _)
        (show j+1 ≤ r by omega) (by rw [step_at i _ _ _ _ (by decide) e]; rfl)
    · refine back.trans ?_
      exact .step (Nat.zero_le _) (show j ≤ r by omega) (Nat.zero_le _)
        (show j-1 ≤ r by omega) (by rw [step_at i _ _ _ _ (by decide) e]; rfl)

/-- Both legs preserve the entire tape, even if the destination is occupied. -/
theorem legs (bs : List Bool) (t : Tape) :
    let r := bs.length + 2
    let u := layout 0 bs t
    Silent walk 0 r (point i 0 0 u) (point i 1 r u) ∧
    Silent walk 0 r (point i 1 r u) (point i 3 0 u) := by
  let r := bs.length + 2
  let u := layout 0 bs t
  have mark : u 0 = .work 0 := by
    unfold u layout
    rw [outside _ _ _ _ (.inl (by decide))]
    simp [put]
  obtain ⟨there,back⟩ := cross_body i bs (put t 0 (.work 0)) 1 r (by unfold r; omega)
  have enter : Silent walk 0 r (point i 0 0 u) (point i 0 1 u) :=
    .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (show 1 ≤ r by unfold r; omega)
      (by rw [step_at i _ _ _ _ (by decide) mark]; rfl)
  have turn : Silent walk 0 r (point i 1 r u) (point i 2 (r-1) u) :=
    .step (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _) (Nat.sub_le r 1)
      (by rw [step_at i _ _ _ _ (by decide) rfl]; rfl)
  have stop : Silent walk 0 r (point i 2 0 u) (point i 3 0 u) :=
    .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by rw [step_at i _ _ _ _ (by decide) mark]; rfl)
  exact ⟨enter.trans there,turn.trans (back.trans stop)⟩


def resume {m : Nat} (w : List Bool) (q : Fin m) (j : Nat) : Internal (13+m) 1 w :=
  ⟨rightLabel 13 q,cursor w w.length (Nat.le_refl _),j,layout 0 (bits w.length) blank⟩

/-- The second control starts in the same tick that ends length computation. -/
theorem handoff {m : Nat} (N : Transducer m 1) (w : List Bool) :
    ∃ t, counter.FirstHalt w t ∧
      (counter.chain N).run w t = resume w N.start 0 ∧
      (counter.chain N).output w t = [] ∧
      (counter.chain N).space w t ≤ (bits w.length).length + 2 := by
  obtain ⟨t,h,e,o,b⟩ := LengthRegister.result w
  obtain ⟨eq,out,space⟩ := Simulates.prefix (chain_left counter N) rfl h t (Nat.le_refl _)
  rw [e] at eq
  exact ⟨t,h,eq,out.trans o,Nat.le_trans (Nat.le_of_eq space) b⟩

abbrev machine := counter.chain walk

def boundary (w : List Bool) := (bits w.length).length + 2

theorem unused (w : List Bool) :
    (resume w (1 : Fin 4) (boundary w)).tape (boundary w) = .blank := by
  unfold resume boundary
  simp only
  rw [frame _ _ _ _ (.inr (by omega))]
  rfl

private theorem earliest {n a : Nat} {M : Transducer n a} (u : Nat) (h : M.Halted w u) :
    ∃ t ≤ u, M.FirstHalt w t := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases earlier : ∃ t < u, M.Halted w t
    · obtain ⟨t,lt,e⟩ := earlier
      obtain ⟨s,le,hs⟩ := ih t lt e
      exact ⟨s,by omega,hs⟩
    exact ⟨u,Nat.le_refl _,h,fun s lt e => earlier ⟨s,lt,e⟩⟩

/-- The turn witnesses the lower bound. The return never increases space. -/
theorem round_trip (w : List Bool) :
    ∃ s t, s < t ∧ machine.run w s = resume w (1 : Fin 4) (boundary w) ∧
      machine.FirstHalt w t ∧ machine.run w t = resume w (3 : Fin 4) 0 ∧
      machine.output w t = [] ∧ machine.space w t = boundary w + 1 := by
  obtain ⟨k,_,entry,out,b⟩ := handoff walk w
  obtain ⟨there,back⟩ := legs (cursor w w.length (Nat.le_refl _)) (bits w.length) blank
  have sim : machine.Simulates walk (rightLabel 13) := chain_right counter walk
  have a := there.transfer sim (by
    intro e
    exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Internal.control e))
  have z := back.transfer sim (by
    intro e
    exact (by decide : (1 : Fin 4) ≠ 3) (congrArg Internal.control e))
  obtain ⟨s,_,turn,os,bs⟩ := a.realize (t := k) entry
  obtain ⟨u,_,last,ou,bu⟩ := z.realize turn
  have halt : machine.Halted w u := by
    unfold Halted machine
    rw [last]
    rfl
  obtain ⟨t,le,first⟩ := earliest u halt
  have lt : s < t := by
    apply Nat.lt_of_not_ge
    intro h
    have stuck := (machine.frozen first.1 (show t ≤ s by omega)).1
    have ht := first.1
    unfold Halted at ht
    rw [← stuck] at ht
    unfold machine at ht
    rw [turn] at ht
    exact Bool.false_ne_true ht
  obtain ⟨eq,oe⟩ := machine.frozen first.1 le
  refine ⟨s,t,lt,turn,first,eq.symm.trans last,oe.symm.trans (ou.trans (os.trans out)),?_⟩
  have lower := machine.head_lt w s
  unfold machine at lower
  rw [turn] at lower
  change boundary w < machine.space w s at lower
  have l := machine.space_mono (w := w) (Nat.le_of_lt lt)
  have r := machine.space_mono (w := w) le
  unfold boundary machine at *
  omega


theorem navigation_logspace (w : List Bool) :
    ∃ t, machine.FirstHalt w t ∧ machine.run w t = resume w (3 : Fin 4) 0 ∧
      machine.output w t = [] ∧ machine.space w t ≤ 5 * (w.length+2).log2 := by
  obtain ⟨_,t,_,_,halt,last,out,space⟩ := round_trip w
  refine ⟨t,halt,last,out,?_⟩
  have := width_bound w.length
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  unfold boundary at space
  omega

end LengthNavigation
end ATL.Complexity
