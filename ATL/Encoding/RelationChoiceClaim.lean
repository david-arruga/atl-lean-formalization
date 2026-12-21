import ATL.Encoding.RelationChoiceProof
import ATL.Complexity.ClaimTruth

/-! The finite cell-claim arena reaches win or lose in bounded depth.
Only for such an arena can avoiding loss replace reaching win. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame

variable {n a H : Nat}

def choiceEq (s : Node n a H) : DecidableEq (Choice s) := by
  cases s <;> simp only [Choice] <;> infer_instance

variable (M : Machine n a) (G : ClaimGame.Board n a H)

def arena : Arena (Node n a H) Choice where
  step := ClaimGame.step M G
  all s := owner s == 1
  bad s := s == .lose
  choose := defaultChoice M
  mark s i j := @decide (i = j) (choiceEq s i j)
  exactMark s i j := @decide_eq_true_iff (i = j) (choiceEq s i j)

def depth : Node n a H → Nat
  | .root => 2*H+3
  | .claim t .. => 2*t.val+1
  | .challenge t .. => 2*t.val+2
  | .win | .lose => 0

theorem decreases (s : Node n a H) (i : Choice s) (w : s ≠ .win) (l : s ≠ .lose) :
    depth (ClaimGame.step M G s i) < depth s := by
  cases s with
  | root =>
    obtain ⟨j,b,u⟩ := i
    rw [ClaimGame.step]
    split <;> simp [depth] <;> omega
  | claim t j x =>
    obtain ⟨t,h⟩ := t
    cases t <;> rw [ClaimGame.step] <;> split <;> simp [depth] <;> omega
  | challenge t j v =>
    change Branch at i
    cases i <;> simp [ClaimGame.step,premise,depth]
  | win => contradiction
  | lose => contradiction

def condition (P : Node n a H → Prop) (s : Node n a H) :=
  if (arena M G).all s then ∀ i, P ((arena M G).step s i)
  else ∃ i, P ((arena M G).step s i)

theorem localStep (P : Node n a H → Prop) (s : Node n a H) :
    (game M G).cpre proposer P s ↔ condition M G P s := by
  by_cases h : owner s = 1
  · rw [challenger_step M G s h,condition,if_pos (show (arena M G).all s by
      change (owner s == 1) = true; simp [h])]
    rfl
  · have e : owner s = 0 := by omega
    rw [proposer_step M G s e,condition,if_neg (show ¬(arena M G).all s by
      change ¬(owner s == 1) = true; simp [h])]
    rfl

theorem unfoldWins (s : Node n a H) :
    Wins M G s ↔ s = .win ∨ condition M G (Wins M G) s := by
  rw [← localStep]
  unfold Wins
  rw [Game.reachUntil_unfold]
  simp only [Game.untilStep,true_and]

theorem invariant : closed (arena M G) (Wins M G) := by
  intro s h
  have l : s ≠ .lose := fun e => not_wins_lose M G (e ▸ h)
  refine ⟨by change (s == .lose) = false; simp [l],?_⟩
  rcases (unfoldWins M G s).mp h with rfl | g
  · exact ⟨(),wins_win M G⟩
  · exact g

theorem reaches {P : Node n a H → Prop} (h : closed (arena M G) P)
    (s : Node n a H) (g : P s) : Wins M G s := by
  by_cases w : s = .win
  · exact (unfoldWins M G s).mpr (.inl w)
  obtain ⟨l,e⟩ := h s g
  have ne : s ≠ .lose := by intro a; subst s; contradiction
  apply (unfoldWins M G s).mpr
  right
  unfold condition
  split
  · rename_i u
    rw [if_pos u] at e
    intro i
    exact reaches h _ (e i)
  · rename_i u
    rw [if_neg u] at e
    obtain ⟨i,hi⟩ := e
    exact ⟨i,reaches h _ hi⟩
termination_by depth s
decreasing_by all_goals exact decreases M G s _ w ne

theorem claim (back : Bool) (s : Node n a H) :
    related (arena M G) back s ↔ Wins M G s := by
  rw [reflects]
  exact ⟨fun ⟨_,h,g⟩ => reaches M G h s g,fun h => ⟨_,invariant M G,h⟩⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph
