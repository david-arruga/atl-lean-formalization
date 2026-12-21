import ATL.Encoding.RelationNumeralPair

namespace ATL.Encoding.Listed.Relation.VM.Numbers
open Forward Validation

structure Saved where
  lmenu : Physical.Tape
  rmenu : Physical.Tape
  players : Physical.Tape
  mask : Physical.Tape
  seed : Local.System Seed.PC

inductive State (K : Nat) where
  | initial (s : Initial.State K)
  | convert (f : Saved) (l r : Numeral.Pair)
  | reject

variable {K : Nat}

def forward : Initial.State K → State K
  | .write l r m s => .convert ⟨l.menus,r.menus,l.agents,m,s⟩ (Numeral.launch l) (Numeral.launch r)
  | _ => .reject

def tick : State K → State K
  | .initial s => if Initial.stopped s then forward s else .initial (Initial.tick s)
  | .convert f l r => .convert f (Numeral.both.tick l) (Numeral.both.tick r)
  | .reject => .reject

def stopped : State K → Bool
  | .initial _ => false
  | .convert _ l r => Numeral.both.stopped l && Numeral.both.stopped r
  | .reject => true

def machine (K : Nat) : Driver (State K) := ⟨tick,stopped⟩
def start (K : Nat) (w : Word) : State K := .initial (Initial.start K w)

def saved (z : Instance) : Saved :=
  ⟨(Numeral.side (source (lhs z))).menus,(Numeral.side (source (rhs z))).menus,
    (Numeral.side (source (lhs z))).agents,Physical.place z.mask.toList.reverse,Initial.ready z⟩

def answer (z : Instance) : State K :=
  .convert (saved z) (Numeral.output (source (lhs z))) (Numeral.output (source (rhs z)))

def target (K : Nat) (w : Word) : State K :=
  match permitted K w with
  | none => .reject
  | some z => answer z

def budget (K B : Nat) := Initial.budget K B + 1 + 2*Numeral.budget (work K B)

theorem link (x : Initial.State K) (h : (Initial.machine K).stopped x = false) :
    (machine K).tick (.initial x) = .initial ((Initial.machine K).tick x) := by
  change Initial.stopped x = false at h
  change tick (.initial x) = _
  rw [tick,h,if_neg (by decide)]
  rfl

theorem fork (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    ∃ n, n ≤ 2*Numeral.budget (work K (pair.bits z).length) ∧
      (machine K).First (forward (Initial.answer z)) n (answer z) := by
  obtain ⟨a,b⟩ := costs z K cap
  have g := Numeral.pairBound _ ok.1 _ a
  have h := Numeral.pairBound _ ok.2 _ b
  exact ⟨_,Nat.max_le.mpr ⟨g,h⟩,
    Driver.sync (Numeral.firstPair _) (Numeral.firstPair _) (Numeral.stable _) (Numeral.stable _)
      (machine K) (State.convert (saved z)) (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem first (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧ (machine K).First (start K w) t (target K w) := by
  obtain ⟨i,a,h⟩ := Initial.first K w
  have g : ∃ n, n ≤ 2*Numeral.budget (work K w.length) ∧
      (machine K).First (tick (.initial (Initial.target K w))) n (target K w) := by
    have e : Initial.stopped (Initial.target K w) := h.stop
    rw [tick,if_pos e]
    unfold Initial.target target
    cases t : permitted K w with
    | none => exact ⟨0,Nat.zero_le _,Driver.immediate _ _ rfl⟩
    | some z =>
      obtain ⟨rfl,c,ok⟩ := (permitted_iff ..).mp t
      exact fork z c ok
  obtain ⟨n,b,v⟩ := g
  exact ⟨i+1+n,by unfold budget; omega,h.thenRun (machine K) State.initial link (fun _ => rfl) v⟩

end ATL.Encoding.Listed.Relation.VM.Numbers
