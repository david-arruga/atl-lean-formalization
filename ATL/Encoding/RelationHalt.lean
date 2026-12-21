import ATL.Encoding.RelationRecovery

namespace ATL.Encoding.Listed.Relation.Reader

def halted : State → Bool
  | none | some (.done,_,_) => true
  | _ => false

theorem fixed (s : State) (h : halted s) (n : Nat) : drive n s = s := by
  have a : tick s = s := by
    rcases s with _ | ⟨p,w,o⟩
    · rfl
    cases p <;> first | rfl | contradiction
  induction n with
  | zero => rfl
  | succ n ih => rw [drive,a,ih]

theorem halted_wanted (K : Nat) (w : Word) : halted (wanted K w) := by
  unfold wanted
  cases (decode w).filter _ <;> rfl

def First (s t : State) (n : Nat) : Prop :=
  drive n s = t ∧ halted t ∧ ∀ j, j < n → halted (drive j s) = false

theorem firstOfTrace {N : Nat} {s t : State} (h : Trace N s t) (stop : halted t) :
    ∃ n, n ≤ N ∧ First s t n := by
  induction N with
  | zero =>
    obtain ⟨i,a,b⟩ := h
    exact ⟨i,a,b,stop,fun j g => by omega⟩
  | succ N ih =>
    by_cases prev : Trace N s t
    · obtain ⟨n,a,b⟩ := ih prev
      exact ⟨n,by omega,b⟩
    obtain ⟨i,a,b⟩ := h
    refine ⟨i,a,b,stop,?_⟩
    intro j lt
    cases e : halted (drive j s) with
    | false => rfl
    | true =>
      apply False.elim
      apply prev
      refine ⟨j,by omega,?_⟩
      rw [← fixed _ e (i-j),← plus,Nat.add_sub_of_le (Nat.le_of_lt lt),b]

theorem first (K : Nat) (w : Word) :
    ∃ n, n ≤ price w.length ∧ First (boot K w) (wanted K w) n := by
  have h := allWords K w
  rw [parse_eq] at h
  exact firstOfTrace h (halted_wanted ..)

theorem polynomial (B : Nat) :
    price B = 4*B^5+8*B^4+8*B^3+12*B^2+34*B+19 := by
  unfold price restCost bodyCost payloadCost rowsCost rowCost directoryCost menuCost proposalCost
  grind +ring

theorem atDeadline (K : Nat) (w : Word) :
    drive (price w.length) (boot K w) = wanted K w := by
  obtain ⟨n,h,e⟩ := allWords K w
  rw [parse_eq] at e
  rw [← Nat.add_sub_of_le h,plus,e,fixed _ (halted_wanted ..)]

theorem recover (K : Nat) (w : Word) (s : PC × Word × Logs) :
    drive (price w.length) (boot K w) = some s ↔
    ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ s = (.done,[],stackImage z) := by
  rw [atDeadline,← parse_eq,parse_iff]

theorem reject (K : Nat) (w : Word) :
    drive (price w.length) (boot K w) = none ↔
    ∀ z, w = pair.bits z → K < z.left.players.val := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp only [Option.mem_def,recover,not_exists,not_and]
  constructor
  · intro h z e
    exact Nat.lt_of_not_ge (fun a => h _ z e a rfl)
  · intro h _ z e a _
    exact Nat.not_le_of_lt (h z e) a

end ATL.Encoding.Listed.Relation.Reader
