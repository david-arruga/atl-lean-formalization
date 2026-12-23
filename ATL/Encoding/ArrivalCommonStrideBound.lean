import ATL.Encoding.ArrivalCommonStrideRow

/-! The dispatcher is linear in the emitted word on nonempty plans.
Loading, cleanup and the second reversal are charged explicitly. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stream

def valid : Command → Prop
  | .copy _ => True
  | .cell p => 0 < p.blocks ∧ 0 < p.span ∧ 0 < p.bits

def validList (cs : List Command) := ∀ c ∈ cs, valid c

theorem word_length (p : Stride.Plan) :
    p.word.length = p.blocks*p.span*(1+p.bits)+1 := by
  rw [Stride.Plan.word,putHeader_length,Stride.output_length,Nat.mul_add,Nat.mul_one]
  omega

theorem cost_bound (c : Command) (h : valid c) : cost c ≤ 22*(bits c).length := by
  cases c with
  | copy v => change 2 ≤ 22 * 1; decide
  | cell p =>
    obtain ⟨hn,hw,hb⟩ := h
    have le := (Stride.charge _ _ _ hn hw hb).2
    have l := Nat.le_mul_of_pos_right p.blocks hw
    have r := Nat.le_mul_of_pos_left p.span hn
    have u := Nat.le_mul_of_pos_left p.bits (Nat.mul_pos hn hw)
    have v := Nat.le_mul_of_pos_right (p.blocks*p.span) hb
    rw [cost,loading,clearing,bits,word_length]
    rw [Nat.mul_add,Nat.mul_one] at le
    rw [Nat.mul_add (p.blocks*p.span) 1,Nat.mul_one]
    omega

theorem total_bound (cs : List Command) (h : validList cs) :
    total cs ≤ 22*(cs.flatMap bits).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [total,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
    exact Nat.add_le_add (cost_bound c (h c List.mem_cons_self))
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem time_bound (cs : List Command) (h : validList cs) :
    2*steps cs ≤ 46*(cs.flatMap bits).length+4 := by
  have b := total_bound cs h
  unfold steps
  omega

theorem valid_literal (v : Word) : validList (literal v) := by
  intro c hc
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  exact True.intro

theorem append {a b : List Command} (ha : validList a) (hb : validList b) :
    validList (a ++ b) := by
  intro c h
  exact (List.mem_append.mp h).elim (ha c) (hb c)

theorem flatten {α : Type} (l : List α) (f : α → List Command)
    (h : ∀ a, validList (f a)) : validList (l.flatMap f) := by
  intro c hc
  obtain ⟨a,_,e⟩ := List.mem_flatMap.mp hc
  exact h a c e

variable (x : GameInput) (s : State x)

theorem valid_plan (a : Player x) (i : Act x s a) : valid (.cell (Stride.plan x s a i)) := by
  obtain ⟨l,r⟩ := Stride.products (x.rows s).menus a
  exact ⟨l,r,indexWidth_pos _⟩

theorem valid_row : validList (commands x s) := by
  apply append (valid_literal _)
  apply append
  · unfold shared
    cases choose x s with
    | none => exact valid_literal [false]
    | some a =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact valid_plan ..
  · apply flatten
    intro a
    unfold menu
    split
    · exact valid_literal [false]
    · apply append (valid_literal _)
      intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      exact valid_plan ..

theorem row_bound : 2*steps (commands x s) ≤ 46*(wire x s).length+4 := by
  rw [← row_eq]
  exact time_bound _ (valid_row x s)

end ATL.Encoding.Listed.Forward.Common.Restricted.Stream
