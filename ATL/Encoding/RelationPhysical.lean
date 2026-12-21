import ATL.Encoding.RelationLoader

namespace ATL.Encoding.Listed.Relation.Reader.Serial.Loader
open Forward.Stack Forward.Physical
variable {K : Nat}

theorem activeRun (K : Nat) (w : Word) (s : Tapes.System) (n : Nat) :
    run n (active K w s) = active K w (Tapes.advance n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (Tapes.pulse s)

theorem frozen (x : Machine K) (h : stopped x) (n : Nat) : run n x = x := by
  have a : tick x = x := by
    obtain ⟨p,c,s⟩ := x
    cases p <;> try contradiction
    change Tapes.stopped s.phase = true at h
    simp [tick,Tapes.pulse,h]
  induction n with
  | zero => rfl
  | succ n ih => rw [run,a,ih]

theorem beforeSetup (K : Nat) (w : Word) (j : Nat) (h : j < setup K w.length) :
    stopped (run j (boot K w)) = false := by
  cases t : stopped (run j (boot K w)) with
  | false => rfl
  | true =>
    have g := frozen _ t (setup K w.length-j)
    rw [← add,Nat.add_sub_of_le (Nat.le_of_lt h),ready] at g
    rw [← g] at t
    contradiction

structure Final (K : Nat) (w : Word) (t : Nat) (ans : Option Logs) : Prop where
  endState : ∃ c, run t (boot K w) = active K w (Tapes.install c) ∧
    stop c.pc ∧ result c = ans
  live : ∀ i, i < t → stopped (run i (boot K w)) = false

theorem transfer (K : Nat) (w : Word) (n : Nat) (ans : Option Logs)
    (h : FirstStop (start K w) n ans) :
    Final K w (setup K w.length+4*n) ans := by
  constructor
  · refine ⟨Serial.run n (start K w),?_,h.finish,h.output⟩
    rw [add,ready,activeRun,Tapes.aligned _ _ h.live]
  intro i hi
  by_cases a : i < setup K w.length
  · exact beforeSetup K w i a
  rw [← Nat.add_sub_of_le (Nat.le_of_not_gt a),add,ready,activeRun]
  exact Tapes.early _ _ h.live _ (by omega)

/-- Blank work tapes, a standard left-to-right input tape, and a fixed
player allowance encoded in the finite set of initialization phases. -/
theorem firstHalt (K : Nat) (w : Word) :
    ∃ t, t ≤ 2*K+55*w.length+7 ∧ Final K w t (read K w) := by
  obtain ⟨n,h,g⟩ := bound K w
  exact ⟨_,by unfold setup; omega,transfer K w n _ g⟩

def observe (x : Machine K) (l : Logs) : Prop :=
  x.body.phase = .fetch .done ∧ x.body.tapes.left = place l.left ∧
    x.body.tapes.out = place l.mask ∧ x.body.tapes.right = place l.right

theorem uniquePlace (u v : Word) (h : place u = place v) : u = v := by
  induction u generalizing v with
  | nil =>
    have e := congrArg Tape.head h
    cases v <;> simp [place] at e ⊢ <;> omega
  | cons b u ih =>
    have head := congrArg Forward.Physical.scan h
    rw [Forward.Physical.top,Forward.Physical.top] at head
    cases v with
    | nil => contradiction
    | cons c v =>
      have t := congrArg (fun z => move z ⟨none,.left⟩) h
      rw [pop,pop] at t
      rw [ih _ t,show b = c from Option.some.inj head]

theorem observe_iff (K : Nat) (w : Word) (c : Config) (hc : stop c.pc) (l : Logs) :
    observe (active K w (Tapes.install c)) l ↔ result c = some l := by
  obtain ⟨p,d⟩ := c
  cases p <;> try contradiction
  · simp only [observe,active,Tapes.install,mapBank,result,beq_self_eq_true,if_true,
      Option.some.injEq,true_and]
    exact ⟨fun ⟨a,b,c⟩ => by rw [uniquePlace _ _ a,uniquePlace _ _ b,uniquePlace _ _ c],
      fun e => by cases e; exact ⟨rfl,rfl,rfl⟩⟩
  · simp [observe,active,Tapes.install,result]

theorem terminal (K : Nat) (w : Word) :
    ∃ t, t ≤ 2*K+55*w.length+7 ∧ stopped (run t (boot K w)) ∧
      (∀ j, j < t → stopped (run j (boot K w)) = false) ∧
      (∀ l, observe (run t (boot K w)) l ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ stackImage z = l) ∧
      ((run t (boot K w)).body.phase = .fetch .bad ↔
        ∀ z, w = pair.bits z → K < z.left.players.val) := by
  obtain ⟨t,a,h⟩ := firstHalt K w
  obtain ⟨c,e,hc,o⟩ := h.endState
  refine ⟨t,a,?_,h.live,?_,?_⟩
  · rw [e]; exact hc
  · intro l; rw [e,observe_iff K w c hc,o,read_iff]
  · rw [e,← read_none,← o]
    obtain ⟨p,d⟩ := c
    cases p <;> try contradiction
    all_goals simp [active,Tapes.install,result]

end ATL.Encoding.Listed.Relation.Reader.Serial.Loader
