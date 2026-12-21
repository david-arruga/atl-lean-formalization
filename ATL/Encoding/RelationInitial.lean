import ATL.Encoding.RelationSeedWire

namespace ATL.Encoding.Listed.Relation.VM.Initial
open Forward Validation

theorem transport {α β : Type} {P : Driver α} {x y : α} {t : Nat} (a : P.First x t y)
    (Q : Driver β) (f : α → β)
    (link : ∀ u, P.stopped u = false → Q.tick (f u) = f (P.tick u))
    (endAt : ∀ u, Q.stopped (f u) = P.stopped u) :
    Q.First (f x) t (f y) := by
  refine ⟨by rw [a.lift Q f link _ (by omega),a.eq],by rw [endAt]; exact a.stop,?_⟩
  intro i h
  rw [a.lift Q f link _ (by omega),endAt]
  exact a.live i h

inductive State (K : Nat) where
  | prepare (s : Prepare.State K)
  | write (l r : Side) (m : Physical.Tape) (s : Local.System Seed.PC)
  | reject

variable {K : Nat}

def forward : Prepare.State K → State K
  | .both l r m => .write (keep l) (keep r) m (launch l r)
  | _ => .reject

def tick : State K → State K
  | .prepare x => if Prepare.stopped x then forward x else .prepare (Prepare.tick x)
  | .write l r m s => .write l r m (Local.pulse Seed.prog s)
  | .reject => .reject

def stopped : State K → Bool
  | .prepare _ => false
  | .write _ _ _ s => Local.stopped Seed.prog s.phase
  | .reject => true

def machine (K : Nat) : Driver (State K) := ⟨tick,stopped⟩
def start (K : Nat) (w : Word) : State K := .prepare (.check (Validation.start K w))

def answer (z : Instance) : State K :=
  .write (keep (Prepare.prepared (source (lhs z)))) (keep (Prepare.prepared (source (rhs z))))
    (Physical.place z.mask.toList.reverse) (ready z)

def target (K : Nat) (w : Word) : State K :=
  match permitted K w with
  | none => .reject
  | some z => answer z

def budget (K B : Nat) := Prepare.budget K B + 1 + 2*Seed.time B B B

theorem link (x : Prepare.State K) (h : (Prepare.machine K).stopped x = false) :
    (machine K).tick (.prepare x) = .prepare ((Prepare.machine K).tick x) := by
  change Prepare.stopped x = false at h
  change tick (.prepare x) = _
  rw [tick,h,if_neg (by decide)]
  rfl

theorem first (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧ (machine K).First (start K w) t (target K w) := by
  obtain ⟨i,a,h⟩ := Prepare.first K w
  have g : ∃ n, n ≤ 2*Seed.time w.length w.length w.length ∧
      (machine K).First (tick (.prepare (Prepare.target K w))) n (target K w) := by
    have e : Prepare.stopped (Prepare.target K w) := h.stop
    rw [tick,if_pos e]
    unfold Prepare.target target
    cases t : permitted K w with
    | none => exact ⟨0,Nat.zero_le _,Driver.immediate _ _ rfl⟩
    | some z =>
      obtain ⟨rfl,_,_⟩ := (permitted_iff ..).mp t
      exact ⟨elapsed z,bound z,transport (writer z) (machine K)
        (State.write (keep (Prepare.prepared (source (lhs z))))
          (keep (Prepare.prepared (source (rhs z)))) (Physical.place z.mask.toList.reverse))
          (fun _ _ => rfl) (fun _ => rfl)⟩
  obtain ⟨n,b,v⟩ := g
  exact ⟨i+1+n,by unfold budget; omega,h.thenRun (machine K) State.prepare link (fun _ => rfl) v⟩

end ATL.Encoding.Listed.Relation.VM.Initial
