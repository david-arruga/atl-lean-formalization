import ATL.Complexity.SuccessorStep

/-! Regular positions for a row of fixed-width fields. The terminal
tag is at the following cell, not on the final digit. -/
namespace ATL.Complexity.FieldDirectory
open Encoding FieldCell FieldPlan

structure Row where
  start : Nat
  width : Nat
  count : Nat
  wide : 0 < width
  nonempty : 0 < count
  clock : Bool

variable (d : Row)
def addr (i : Nat) := d.start+i*d.width
def finish := addr d d.count

theorem stride (i : Nat) : addr d (i+1) = addr d i+d.width := by
  rw [addr,addr,Nat.succ_mul,Nat.add_assoc]

theorem strict {i j : Nat} (h : i < j) : addr d i < addr d j :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h d.wide) _

theorem room (i : Nat) : d.start+i ≤ addr d i :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_right _ d.wide) _

theorem range {i : Nat} (h : i < d.count) :
    d.start+i < addr d (i+1) ∧ addr d (i+1) ≤ finish d := by
  have := room d (i+1)
  exact ⟨by omega,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _⟩

def tag (j : Int) : Tag :=
  if j = d.start then .first else if j = finish d then .last
  else if (List.range d.count).any (fun n => j == (addr d n : Int)) then .more else .plain

theorem first (j : Int) : tag d j = .first ↔ j = d.start := by
  unfold tag
  split <;> (try split) <;> (try split) <;> simp_all

theorem atStart {i : Nat} (h : i < d.count) : tag d (addr d i) ≠ .plain := by
  have p : (List.range d.count).any (fun n => (addr d i : Int) == addr d n) = true :=
    List.any_eq_true.mpr ⟨i,List.mem_range.mpr h,by simp⟩
  unfold tag
  rw [p]
  split <;> simp <;> split <;> simp

theorem endTag : tag d (finish d) = .last := by
  have := room d d.count
  have := d.nonempty
  unfold finish tag
  simp [finish]; omega

theorem next {i : Nat} (h : i < d.count) :
    tag d (addr d (i+1)) = if i+1 < d.count then .more else .last := by
  split
  · rename_i lt
    have := (range d h).1
    have ne := strict d lt
    have p : (List.range d.count).any (fun n => (addr d (i+1) : Int) == addr d n) = true :=
      List.any_eq_true.mpr ⟨i+1,List.mem_range.mpr lt,by simp⟩
    rw [tag,if_neg (by omega),if_neg (by unfold finish; omega),if_pos p]
  · rw [show i+1 = d.count by omega]; exact endTag d

theorem inside {i : Nat} (h : i < d.count) (j : Int)
    (lo : addr d i < j) (hi : j < addr d (i+1)) : tag d j = .plain := by
  have := room d i
  have := (range d h).2
  rw [tag,if_neg (by omega),if_neg (by omega),if_neg]
  intro bad
  obtain ⟨n,_,e⟩ := List.any_eq_true.mp bad
  have eq := eq_of_beq e
  rcases Nat.lt_or_ge i n with lt | le
  · have : addr d (i+1) ≤ addr d n := Nat.add_le_add_left (Nat.mul_le_mul_right d.width lt) d.start
    unfold addr at *
    omega
  · have := Nat.add_le_add_left (Nat.mul_le_mul_right d.width le) d.start
    unfold addr at *
    omega

end ATL.Complexity.FieldDirectory
