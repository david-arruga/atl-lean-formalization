import ATL.Encoding.RowCost

/-! The complete validation pass attempts at most one more field than there
are bits. It does not assign unit machine time to a field. -/
namespace ATL.Encoding.GameCost
open Block Skip ScanCost

def syntaxPass (k p : Nat) : Nat → Nat → Word → Run Bool
  | _, 0, w => success w.isEmpty w
  | 0, _+1, w => success false w
  | t+1, m+1, w => step (attempt (TreeScan.token k p w)) fun d => syntaxPass k p t (m+d)

theorem syntax_bound (k p t m : Nat) (w : Word) :
    Bounded w (syntaxPass k p t m w) := by
  induction t generalizing w m with
  | zero => cases m <;> exact success_bound ..
  | succ t ih =>
    cases m with
    | zero => exact success_bound ..
    | succ m =>
      rw [syntaxPass]
      apply compose _ (fun d r => ih (m+d) r)
      apply charge
      intro d r h
      have := (TreeScan.progress h).1
      omega

def answer (x : Run Bool) : Bool := ((x.1.map Prod.fst).getD false)

theorem syntax_eq (k p t m : Nat) (w : Word) :
    answer (syntaxPass k p t m w) = TreeScan.run k p t m w := by
  induction t generalizing w m with
  | zero => cases m <;> rfl
  | succ t ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [syntaxPass,TreeScan.run]
      unfold answer
      rw [erase]
      simp only [attempt]
      cases TreeScan.token k p w with
      | none => rfl
      | some a => exact ih _ _

def scan (w : Word) : Run Bool :=
  step (header w) fun k a =>
    step (header a) fun p b =>
      step (header b) fun q c =>
        step (dest q.val c) fun _ d =>
          step (RowCost.rows k.val p.val q.val q.val d) fun _ e =>
            syntaxPass k.val p.val (e.length / 3) 1 e

theorem bounded (w : Word) : Bounded w (scan w) := by
  unfold scan
  apply compose (header_bound w)
  intro k a
  apply compose (header_bound a)
  intro p b
  apply compose (header_bound b)
  intro q c
  apply compose (dest_bound ..)
  intro _ d
  exact compose (RowCost.rows_bound _ _ _ _ p.property d) (fun _ e => syntax_bound ..)

theorem answer_step {α : Type} (x : Run α) (f : α → Word → Run Bool) :
    answer (step x f) = (x.1.any fun a => answer (f a.1 a.2)) := by
  rcases x with ⟨_|⟨a,r⟩,n⟩ <;> rfl

private theorem accept_bind {α : Type} (x : Option α) (f : α → Option Bool) :
    (x.bind f == some true) = x.any (fun a => f a == some true) := by
  cases x <;> rfl

private theorem accept_some (b : Bool) : (some b == some true) = b := by cases b <;> rfl

private theorem any_tag (x : Option Word) (f : Unit × Word → Bool) :
    (tag x).any f = x.any (fun r => f ((),r)) := by cases x <;> rfl

theorem agrees (w : Word) : answer (scan w) = GameScan.valid w := by
  simp only [scan,answer_step,header,attempt,dest,RowCost.rows_eq,syntax_eq,
    GameScan.valid,GameScan.scan,TreeScan.valid,bind,accept_bind,accept_some,any_tag]

theorem validation (w : Word) :
    answer (scan w) = (decodeGame w).isSome ∧ (scan w).2 ≤ w.length+1 :=
  ⟨(agrees w).trans (GameScan.agrees w),total (bounded w)⟩

theorem valid_bound {w : Word} (ok : answer (scan w) = true) :
    (scan w).2 ≤ w.length := by
  have b := bounded w
  unfold Bounded at b
  split at b
  · rename_i h
    simp [answer,h] at ok
  · omega

end ATL.Encoding.GameCost
