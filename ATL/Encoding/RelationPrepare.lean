import ATL.Encoding.RelationParallel

namespace ATL.Encoding.Listed.Relation.VM.Prepare
open Forward Physical Validation

inductive State (K : Nat) where
  | check (x : Validation.State K)
  | both (l r : Local.System Unpack.PC) (m : Tape)
  | reject

variable {K : Nat}

def tick : State K → State K
  | .check (.pass l r m) => .both (Unpack.init l) (Unpack.init r) m
  | .check .reject => .reject
  | .check x => .check (Validation.tick x)
  | .both l r m => .both (Local.pulse Unpack.prog l) (Local.pulse Unpack.prog r) m
  | .reject => .reject

def stopped : State K → Bool
  | .check _ => false
  | .both l r _ => Local.stopped Unpack.prog l.phase && Local.stopped Unpack.prog r.phase
  | .reject => true

def machine (K : Nat) : Driver (State K) := ⟨tick,stopped⟩
def validator (K : Nat) : Driver (Validation.State K) := ⟨Validation.tick,Validation.stopped⟩

theorem validate (x : Validation.State K) (n : Nat) :
    (validator K).run n x = Validation.run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

theorem initial (K : Nat) (w : Word) :
    ∃ t, t ≤ price K w.length ∧ (validator K).First (start K w) t (finish K w) := by
  obtain ⟨t,a,g,h⟩ := Validation.first K w
  exact ⟨t,a,by rw [validate,g],done ..,fun i e => by rw [validate]; exact h i e⟩

theorem link (x : Validation.State K) (h : (validator K).stopped x = false) :
    (machine K).tick (.check x) = .check ((validator K).tick x) := by
  cases x <;> first | rfl | contradiction

def prepared (z : Source) := Local.install (Unpack.ready (Consumer.image z) .done)
def answer (z : Instance) : State K :=
  .both (prepared (source (lhs z))) (prepared (source (rhs z))) (place z.mask.toList.reverse)

def target (K : Nat) (w : Word) : State K :=
  match permitted K w with
  | none => .reject
  | some z => answer z

def budget (K B : Nat) := price K B + 1 + 2*Unpack.budget (work K B)

theorem fork (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    ∃ n, n ≤ 2*Unpack.budget (work K (pair.bits z).length) ∧
      (machine K).First (tick (.check (success z))) n (answer z) := by
  obtain ⟨a,b⟩ := costs z K cap
  obtain ⟨h,u⟩ := Unpack.onTape _ ok.1 _ a
  obtain ⟨j,v⟩ := Unpack.onTape _ ok.2 _ b
  have x := Driver.localFirst _ u
  have y := Driver.localFirst _ v
  exact ⟨_,Nat.max_le.mpr ⟨h,j⟩,Driver.sync x y (Driver.localStable _ _ x.stop)
    (Driver.localStable _ _ y.stop) (machine K)
    (fun l r => .both l r (place z.mask.toList.reverse)) (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem first (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧ (machine K).First (.check (start K w)) t (target K w) := by
  obtain ⟨i,a,h⟩ := initial K w
  have g : ∃ n, n ≤ 2*Unpack.budget (work K w.length) ∧
      (machine K).First (tick (.check (finish K w))) n (target K w) := by
    unfold finish target
    cases e : permitted K w with
    | none => exact ⟨0,Nat.zero_le _,Driver.immediate _ _ rfl⟩
    | some z =>
      obtain ⟨rfl,c,ok⟩ := (permitted_iff ..).mp e
      exact fork z c ok
  obtain ⟨n,b,v⟩ := g
  exact ⟨i+1+n,by unfold budget; omega,h.thenRun (machine K) State.check link (fun _ => rfl) v⟩

end ATL.Encoding.Listed.Relation.VM.Prepare
