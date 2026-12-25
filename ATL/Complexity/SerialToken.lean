import ATL.Complexity.SerialForest

namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def has := Prog.atom fun i c => {write := c,flag := i.isSome}
def pop := Prog.atom fun i c => {write := c,flag := i.getD false,take := true}
def bit (z o : Prog) := guard has (.branch pop o z)

variable {w r x y : Word} {B : Nat} {s : State} {b : Bool} {v : Word} {p : Nat}

theorem bit_nil (z o : Prog) : Run w B (bit z o) (base [] x y) (base [] x y) false [] :=
  no (plain (Nat.zero_le _) rfl) (skip (Nat.zero_le _) false)

theorem pop_run (a : Bool) : Run w B pop (base (a :: r) x y) (base r x y) a [] := by
  have g := Run.atom (s := base (a :: r) x y) (w := w) (B := B)
    (r := fun i c => {write := c,flag := i.getD false,take := true}) rfl (Nat.zero_le _)
  simpa [pop,base,advance,Transducer.move] using g

theorem bit_cons {z o : Prog} {a : Bool}
    (h : Run w B (if a then o else z) (base r x y) s b v) :
    Run w B (bit z o) (base (a :: r) x y) s b v :=
  proceed (plain (Nat.zero_le _) rfl) (.branch (pop_run a) h)

def finish := Prog.atom fun _ c => {write := c,flag := false,move := .right}

theorem finish_run (h : 0 < B) :
    Run w B finish (base r x y) (point r x y 1) false [] := by
  have g := Run.atom (s := base r x y) (w := w) (B := B)
    (r := fun _ c => {write := c,flag := false,move := .right}) rfl h
  simpa [finish,base,point,advance,Transducer.move] using g

def leaf := guard (seq seek compareField) (.branch decDebt (pass true) finish)
def unary := pass true
def modal := bit unary stop
def body := bit (bit (bit leaf unary) (bit (inc false) modal))
  (bit (bit modal stop) stop)

/-- At the final leaf a one-cell offset signals completion.
A stopped scan at home is a rejection. -/
def Result (w : Word) (B : Nat) (q : Prog) (r x y : Word) :
    Option (Nat × Word) → Prop
  | none => ∃ t, Run w B q (base r x y) (base t x y) false []
  | some (0,t) => Run w B q (base r x y)
      (point t x (shrink y) (if value y = 0 then 1 else 0)) (decide (value y ≠ 0)) []
  | some (1,t) => Run w B q (base r x y) (base t x y) true []
  | some (2,t) => Run w B q (base r x y) (base t x (bump y)) true []
  | _ => False

theorem cons_result {z o : Prog} {a : Bool} {k : Option (Nat × Word)}
    (h : Result w B (if a then o else z) r x y k) :
    Result w B (bit z o) (a :: r) x y k := by
  unfold Result at *
  split at h
  all_goals first | exact bit_cons h | exact h | exact ⟨_,bit_cons h.choose_spec⟩

theorem leaf_run (sz : x.length = indexWidth p) (e : value x + 1 = p)
    (rx : x.length ≤ B) (ry : y.length ≤ B) :
    Result w B leaf r x y ((readIndex p r).map fun it => (0,it.2)) := by
  have pos := indexWidth_pos p
  obtain ⟨t,g,d⟩ := compare_run (w := w) (y := y) (r := r) x [] (List.append_nil x).symm
    (by omega) rx
  have z := thenRun (seek_run 0 (Nat.zero_le _) rx) g
  cases a : readIndex p r with
  | none =>
    have bad : ¬ valid x r := by
      rw [valid_index sz e]
      rintro ⟨i,u,rfl⟩
      rw [readIndex_putIndex] at a
      contradiction
    rw [decide_eq_false bad] at z
    exact ⟨t,abort z (Nat.zero_le _)⟩
  | some pair =>
    obtain ⟨i,u⟩ := pair
    have eq := (readIndex_iff ..).mp a
    have ok := (valid_index sz e r).mpr ⟨i,u,eq⟩
    have tu : t = u := by
      rw [d ok,eq,← List.nil_append u,putIndex_append,sz]
      simp [← show (putIndex i []).length = indexWidth p by simp [putIndex_length]]
    subst t
    rw [decide_eq_true ok] at z
    have k := dec_run (w := w) (r := u) x y ry
    change Run _ _ _ _ (point u x (shrink y) _) _ _
    apply proceed z
    by_cases zero : value y = 0
    · simp only [zero,↓reduceIte,ne_eq,not_true_eq_false,decide_false] at k ⊢
      exact no k (finish_run (by omega))
    · rw [decide_eq_true zero] at k ⊢
      rw [if_neg zero]
      exact yes k (skip (Nat.zero_le _) true)

theorem body_run (sz : x.length = indexWidth p) (e : value x + 1 = p)
    (rx : x.length ≤ B) (ry : y.length ≤ B) :
    Result w B body r x y (token p r) := by
  unfold body
  cases r with
  | nil => exact ⟨_,bit_nil ..⟩
  | cons a r =>
    cases a <;> apply cons_result <;> cases r with
    | nil => exact ⟨_,bit_nil ..⟩
    | cons b r =>
      cases b <;> apply cons_result
      all_goals first | exact ⟨_,skip (Nat.zero_le _) false⟩ | skip
      all_goals cases r with
      | nil => exact ⟨_,bit_nil ..⟩
      | cons c r =>
        cases c <;> apply cons_result
        all_goals first
          | exact leaf_run sz e rx ry
          | exact skip (Nat.zero_le _) true
          | exact inc_run false y x ry
          | exact ⟨_,skip (Nat.zero_le _) false⟩
          | skip
        all_goals cases r with
        | nil => exact ⟨_,bit_nil ..⟩
        | cons d r =>
          cases d <;> apply cons_result
          · exact skip (Nat.zero_le _) true
          · exact ⟨_,skip (Nat.zero_le _) false⟩

end ATL.Complexity.Serial
