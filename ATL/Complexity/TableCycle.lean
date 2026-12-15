import ATL.Complexity.MenuCall

/-! A conditional implementation of the table traversal. The field
machine must handle all suffixes of the given payload and return to the
delimiter on success. Its right window can encode the moving cursor. -/
namespace ATL.Complexity.TableCycle
open Encoding Block Skip DecisionLink WidthControl MenuCarry MenuSweep MenuStream MenuLayout MenuCall

variable {k n : Nat} (M : Machine n 3) (q : Nat) (d : Menus k) (l : Strip)
  (R : Word → Strip) (B : Nat) (payload : Word)

def Field : Prop :=
  ∀ (ds : Digits), Ready d ds → ∀ w : Word, (∃ u, payload = u ++ w) →
    match dropValue (index q) w with
    | none => ∃ t ≤ B, ∃ j v, Call M (pos l d+1) (frame l ds (R w)) t false j v
    | some r => ∃ t ≤ B, Call M (pos l d+1) (frame l ds (R w)) t true (pos l d)
        (frame l ds (R r))

def unitCost := B + 2*((positive.seq k).bits d).length + 4

def Runs (ds : Digits) (w : Word) (out : Option Word) (budget : Nat) : Prop :=
  ∃ t ≤ budget, ∃ j v, Call (DecisionCycle.loop M carry) (pos l d+1) (frame l ds (R w))
    t out.isSome j v ∧ ∀ r, out = some r → j = pos l d+1 ∧ v = frame l (fresh d) (R r)

variable {M q d l R B payload}

theorem run (spec : Field M q d l R B payload) {ds : Digits} (h : Ready d ds)
    (fuel : Nat) {w : Word} (suf : ∃ u, payload = u ++ w) (lt : w.length / indexWidth q < fuel) :
    Runs M d l R ds w (scan q fuel ds w) (fuel * unitCost d B) := by
  induction fuel generalizing ds w with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    have p := spec ds h w suf
    rw [scan,Nat.succ_mul]
    dsimp only [bind]
    cases e : dropValue (index q) w with
    | none =>
      rw [e] at p
      obtain ⟨t,le,j,v,a⟩ := p
      exact ⟨t,by unfold unitCost; omega,j,v,DecisionCycle.reject carry a,by simp⟩
    | some r =>
      rw [e] at p
      obtain ⟨t,le,a⟩ := p
      obtain ⟨u,le',b⟩ := MenuCall.step l (R r) h
      rw [Option.bind_some]
      cases f : inc ds with
      | none =>
        rw [(last h f).2,f] at b
        exact ⟨t+1+u,by unfold unitCost; omega,_,_,DecisionCycle.done a b,
          by intro x hx; cases hx; exact ⟨rfl,rfl⟩⟩
      | some es =>
        rw [result,f] at b
        have small : r.length / indexWidth q < n := by
          rw [consumed e,Nat.add_comm,Nat.add_div_right _ (indexWidth_pos q)] at lt
          omega
        have tail : ∃ u, payload = u ++ r := by
          obtain ⟨v,hv⟩ := suf
          obtain ⟨i,hi⟩ := (drop_exact _ ..).mp e
          exact ⟨v ++ (index q).bits i,by rw [hv,hi,List.append_assoc]⟩
        obtain ⟨s,le'',j,v,c,post⟩ := ih (more h f).1 tail small
        exact ⟨t+1+u+1+s,by unfold unitCost at *; omega,j,v,DecisionCycle.again a b c,post⟩

theorem table (spec : Field M q d l R B payload) :
    Runs M d l R (fresh d) payload (RowScan.successors q (entries d) payload)
      ((payload.length / indexWidth q + 1) * unitCost d B) := by
  let n := payload.length / indexWidth q + 1
  have a := run spec (ds := fresh d) (layout d).1 n (w := payload) ⟨[],rfl⟩ (Nat.lt_succ_self _)
  have e := (MenuOrdinal.reset_spec (fresh d)).2.2.1
  rw [(layout d).1] at e
  rw [scan_eq q _ (d := d) (layout d).1 (Nat.lt_succ_self _),e,Nat.sub_zero] at a
  rw [← agrees,MenuStream.read,scan_eq q _ (d := d) (layout d).1
    (Nat.lt_succ_of_le (Nat.div_le_self ..)),e,Nat.sub_zero]
  exact a

end ATL.Complexity.TableCycle
