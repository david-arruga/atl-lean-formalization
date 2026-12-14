import ATL.Complexity.Clock
import ATL.Game.TurnBased

/-! A turn-based game for the finite cell recurrence. An invalid proposal
leads to Lose, keeping every action menu total even for impossible claims. -/
namespace ATL.Complexity.ClaimGame
open Circular

inductive Branch where
  | left | center | right
  deriving DecidableEq

abbrev Triple (n a : Nat) := Cell n a × Cell n a × Cell n a

inductive Node (n a H : Nat) where
  | root
  | claim (t : Fin (H+1)) (i : Index H) (x : Cell n a)
  | challenge (t : Fin H) (i : Index H) (xyz : Triple n a)
  | win
  | lose
  deriving DecidableEq

variable {n a H : Nat}
abbrev Board (n a H : Nat) := Layout (Index H) n a

def owner : Node n a H → Fin 2
  | .challenge .. => 1
  | _ => 0

def Choice : Node n a H → Type
  | .root => Index H × Symbol a × Fin n
  | .claim .. => Triple n a
  | .challenge .. => Branch
  | .win | .lose => Unit

def defaultChoice (M : Machine n a) : (s : Node n a H) → Choice s
  | .root => (⟨0,by unfold width; omega⟩,.blank,M.start)
  | .claim .. => (⟨.blank,none⟩,⟨.blank,none⟩,⟨.blank,none⟩)
  | .challenge .. => .center
  | .win | .lose => ()

variable (M : Machine n a) (G : Board n a H)

/-- The stored time at a challenge is already the predecessor time. -/
def premise (t : Fin H) (i : Index H) (v : Triple n a) : Branch → Node n a H
  | .left => .claim t.castSucc (G.left i) v.1
  | .center => .claim t.castSucc i v.2.1
  | .right => .claim t.castSucc (G.right i) v.2.2

def step : (s : Node n a H) → Choice s → Node n a H
  | .root, (i,b,q) =>
    if M.answer q = some true then .claim (Fin.last H) i ⟨b,some q⟩ else .lose
  | .claim ⟨0,_⟩ i x, _ => if G.seed i = x then .win else .lose
  | .claim ⟨t+1,h⟩ i x, v =>
    if M.localRule v.1 v.2.1 v.2.2 = x then
      .challenge ⟨t,Nat.lt_of_succ_lt_succ h⟩ i v
    else .lose
  | .challenge t i v, b => premise G t i v b
  | .win, _ => .win
  | .lose, _ => .lose

/-- Only the owner can supply a choice. Every other action is a function
from an empty type and is therefore unique. -/
def game : Game (Fin 2) (Node n a H) where
  Action s p := p = owner s → Choice s
  actionNonempty s _ := ⟨fun _ => defaultChoice M s⟩
  next s j := step M G s (j (owner s) rfl)

theorem inactive (s : Node n a H) (p : Fin 2) (h : p ≠ owner s) :
    Subsingleton ((game M G).Action s p) :=
  ⟨fun _ _ => funext fun e => (h e).elim⟩

theorem turnBased : (game M G).TurnBased :=
  fun s => ⟨owner s, inactive M G s⟩

def proposer (p : Fin 2) : Prop := p = 0

theorem proposer_step (s : Node n a H) (own : owner s = 0) (P : Node n a H → Prop) :
    (game M G).cpre proposer P s ↔ ∃ v, P (step M G s v) := by
  have ctrl := (game M G).controls_of_singleton_others (inactive M G s)
  rw [ctrl.cpre_of_member (C := proposer) own]
  exact ⟨fun ⟨j,h⟩ => ⟨j (owner s) rfl,h⟩, fun ⟨v,h⟩ => ⟨fun _ _ => v,h⟩⟩

theorem challenger_step (s : Node n a H) (own : owner s = 1) (P : Node n a H → Prop) :
    (game M G).cpre proposer P s ↔ ∀ v, P (step M G s v) := by
  have ctrl := (game M G).controls_of_singleton_others (inactive M G s)
  have out : ¬ proposer (owner s) := by rw [own]; exact (by decide : (1 : Fin 2) ≠ 0)
  rw [ctrl.cpre_of_nonmember out]
  exact ⟨fun h v => h (fun _ _ => v), fun h j => h (j (owner s) rfl)⟩

/-- Maximum remaining moves to either sink. -/
def rank : Node n a H → Nat
  | .root => 2 * H + 2
  | .claim t .. => 2 * t.val + 1
  | .challenge t .. => 2 * t.val + 2
  | .win | .lose => 0

theorem rank_step (s : Node n a H) (v : Choice s) :
    rank (step M G s v) ≤ rank s - 1 := by
  cases s with
  | root =>
    obtain ⟨i,b,q⟩ := v
    rw [step]
    split <;> simp [rank] <;> omega
  | claim t i x =>
    obtain ⟨_|t,h⟩ := t <;> rw [step] <;> split <;> simp [rank] <;> omega
  | challenge t i xyz =>
    change Branch at v
    cases v <;> simp [step, premise, rank] <;> omega
  | win | lose => exact Nat.le_refl 0

theorem sink_by_deadline {C : Fin 2 → Prop} {F : (game M G).Strategy C}
    {path : Nat → Node n a H} (out : (game M G).Outcome C .root F path)
    {t : Nat} (le : 2 * H + 2 ≤ t) : path t = .win ∨ path t = .lose := by
  have bound (u : Nat) : rank (path u) ≤ 2 * H + 2 - u := by
    induction u with
    | zero => rw [out.1]; exact Nat.le_refl _
    | succ u ih =>
      obtain ⟨j,_,e⟩ := out.2 u
      rw [← e]
      exact Nat.le_trans (rank_step M G (path u) (j _ rfl)) (by omega)
  have := bound t
  cases h : path t <;> rw [h] at this <;> simp [rank] at this ⊢ <;> omega

end ATL.Complexity.ClaimGame
