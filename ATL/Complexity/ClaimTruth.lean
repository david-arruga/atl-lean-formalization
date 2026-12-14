import ATL.Complexity.ClaimGame

/-! Winning the reachability game is equivalent to a true cell claim.
The same ATL formula works at the root for every machine and word. -/
namespace ATL.Complexity.ClaimGame
open Circular

variable {n a H : Nat} (M : Machine n a) (G : Board n a H)

def Wins (s : Node n a H) : Prop :=
  (game M G).reachUntil proposer (fun _ => True) (fun u => u = .win) s

private theorem unfold_wins (s : Node n a H) :
    Wins M G s ↔ s = .win ∨ (game M G).cpre proposer (Wins M G) s := by
  unfold Wins
  rw [Game.reachUntil_unfold]
  simp only [Game.untilStep, true_and]

theorem wins_win : Wins M G .win :=
  (unfold_wins M G .win).mpr (.inl rfl)

/-- The self-loop alone cannot justify membership in the least fixed point. -/
theorem not_wins_lose : ¬ Wins M G .lose := by
  intro h
  refine (game M G).reachUntil_induction proposer (fun _ => True) (fun u => u = .win)
    (fun s => s ≠ .lose) ?_ h rfl
  intro s stepH e
  subst s
  rcases stepH with hit | ⟨_,force⟩
  · contradiction
  · obtain ⟨v,hv⟩ := (proposer_step M G .lose rfl _).mp force
    exact hv rfl

theorem wins_challenge (t : Fin H) (i : Index H) (v : Triple n a) :
    Wins M G (.challenge t i v) ↔
      Wins M G (.claim t.castSucc (G.left i) v.1) ∧
      Wins M G (.claim t.castSucc i v.2.1) ∧
      Wins M G (.claim t.castSucc (G.right i) v.2.2) := by
  rw [unfold_wins, challenger_step M G _ rfl]
  simp only [reduceCtorEq, false_or]
  constructor
  · exact fun h => ⟨h Branch.left,h Branch.center,h Branch.right⟩
  · rintro ⟨l,m,r⟩ b
    change Branch at b
    cases b
    · exact l
    · exact m
    · exact r

theorem wins_zero (i : Index H) (x : Cell n a) :
    Wins M G (.claim 0 i x) ↔ G.seed i = x := by
  rw [unfold_wins, proposer_step M G _ rfl]
  simp only [reduceCtorEq, false_or]
  have go (v : Choice (.claim 0 i x)) : step M G (.claim 0 i x) v =
      if G.seed i = x then .win else .lose := rfl
  simp only [go]
  split
  · exact ⟨fun _ => by assumption, fun _ => ⟨(x,x,x),wins_win M G⟩⟩
  · exact ⟨fun ⟨_,h⟩ => (not_wins_lose M G h).elim, fun h => by contradiction⟩

theorem wins_succ (t : Fin H) (i : Index H) (x : Cell n a) :
    Wins M G (.claim t.succ i x) ↔
      ∃ l m r, M.localRule l m r = x ∧ Wins M G (.challenge t i (l,m,r)) := by
  rw [unfold_wins, proposer_step M G _ rfl]
  simp only [reduceCtorEq, false_or]
  constructor
  · rintro ⟨⟨l,m,r⟩,h⟩
    change Wins M G (if M.localRule l m r = x then .challenge t i (l,m,r) else .lose) at h
    split at h
    · exact ⟨l,m,r,by assumption,h⟩
    · exact (not_wins_lose M G h).elim
  · rintro ⟨l,m,r,e,h⟩
    refine ⟨(l,m,r),?_⟩
    change Wins M G (if M.localRule l m r = x then .challenge t i (l,m,r) else .lose)
    rw [if_pos e]
    exact h

theorem wins_claim (t : Fin (H+1)) (i : Index H) (x : Cell n a) :
    Wins M G (.claim t i x) ↔ G.Claim M t.val i x := by
  obtain ⟨t,ht⟩ := t
  induction t generalizing i x with
  | zero => exact wins_zero M G i x
  | succ t ih =>
    let u : Fin H := ⟨t,Nat.lt_of_succ_lt_succ ht⟩
    change Wins M G (.claim u.succ i x) ↔ G.Claim M (t+1) i x
    have prev (j : Index H) (y : Cell n a) :
        Wins M G (.claim u.castSucc j y) ↔ G.Claim M t j y :=
      ih j y (Nat.lt_of_succ_lt ht)
    rw [wins_succ, Layout.Claim]
    simp only [wins_challenge, prev]

theorem wins_root : Wins M G .root ↔ G.Reports M H true := by
  rw [unfold_wins, proposer_step M G _ rfl]
  simp only [reduceCtorEq, false_or]
  constructor
  · rintro ⟨⟨i,b,q⟩,h⟩
    rw [step] at h
    split at h
    · exact ⟨i,b,q,(wins_claim M G ..).mp h,by assumption⟩
    · exact (not_wins_lose M G h).elim
  · rintro ⟨i,b,q,h,e⟩
    refine ⟨(i,b,q),?_⟩
    rw [step, if_pos e]
    exact (wins_claim M G ..).mpr h

def model : Model (Fin 2) (Node n a H) (Fin 1) where
  toGame := game M G
  label s _ := s = .win

def query : Formula (Fin 2) (Fin 1) := Formula.eventually 0 proposer (.atom 0)

theorem query_iff (s : Node n a H) :
    (model M G).Satisfies query s ↔ Wins M G s := by
  rw [query, Model.satisfies_eventually_iff]
  constructor
  · rintro ⟨F,h⟩
    refine ⟨F,fun path out => ?_⟩
    obtain ⟨i,e⟩ := h path out
    exact ⟨i,e,fun _ _ => trivial⟩
  · rintro ⟨F,h⟩
    refine ⟨F,fun path out => ?_⟩
    obtain ⟨i,e,_⟩ := h path out
    exact ⟨i,e⟩

theorem query_root :
    (model M G).Satisfies query .root ↔ G.Reports M H true := by
  rw [query_iff, wins_root]

theorem machine_iff (w : List Bool) (hw : w.length ≤ H) :
    (model M (M.circle H w)).Satisfies query .root ↔ M.observe w H = some true := by
  rw [query_root, M.circle_reports_iff hw (Nat.le_refl H)]

theorem reduction {L : Language} {T : Nat → Nat} (h : M.DecidesWithin L T) (w : List Bool) :
    let H := horizon (bits w.length (T w.length))
    (model M (M.circle H w)).Satisfies query .root ↔ L w := by
  dsimp only
  rw [query_root]
  exact (h.explicit_reports w).1

theorem impossible_claim (t : Fin H) (i : Index H) (x : Cell n a)
    (bad : ∀ l m r, M.localRule l m r ≠ x) :
    ¬ Wins M G (.claim t.succ i x) := by
  rw [wins_succ]
  rintro ⟨l,m,r,e,_⟩
  exact bad l m r e

/-- A single machine and exponent work for all words. The resulting models
still need to be numbered and serialized by a space-bounded transducer. -/
theorem of_inP {L : Language} (h : InP L) :
    ∃ k n a : Nat, ∃ D : Machine n a, ∀ w : List Bool,
      let budget := (w.length + 2)^k
      let H := horizon (bits w.length budget)
      width H ≤ 8 * max 1 (max w.length budget) ∧
      (game D (D.circle H w)).TurnBased ∧
      ((model D (D.circle H w)).Satisfies query .root ↔ L w) := by
  obtain ⟨k,n,a,D,decides⟩ := h
  exact ⟨k,n,a,D,fun w => ⟨(bits_spec ..).2,turnBased D _,reduction D decides w⟩⟩

end ATL.Complexity.ClaimGame
