import ATL.Complexity.SerialHeader

/-! Printing starts only on validated words. Every pass can reuse the
maximum-index track left by validation. -/
namespace ATL.Complexity.Serial
open Encoding

def emit (a : Bool) := Prog.atom fun _ c => {write := c,emit := some a}
def literal : Word → Prog
  | [] => pass true
  | a :: l => seq (emit a) (literal l)

variable {w r x y t : Word} {B p : Nat}

theorem emit_run (a : Bool) :
    Run w B (emit a) (base r x y) (base r x y) true [a] := by
  have g := Run.atom (s := base r x y) (w := w) (B := B)
    (r := fun _ c => {write := c,emit := some a}) rfl (Nat.zero_le _)
  simpa [emit,advance,base,Transducer.move] using g

theorem literal_run (l : Word) :
    Run w B (literal l) (base r x y) (base r x y) true l := by
  induction l with
  | nil => exact skip (Nat.zero_le _) true
  | cons a l ih => exact thenRun (emit_run a) ih

def headerLoop (d : Bool) := Prog.loop (.atom fun i c =>
  {write := c,flag := i.getD false,take := i.getD false,
    emit := if d && i.getD false then some true else none})

def introPass (d : Bool) := seq (eat false) (seq (eat false) (seq (headerLoop d) (eat d)))

theorem header_run (d : Bool) (p : Nat) :
    Run w B (headerLoop d) (base (putHeader p r) x y) (base (false :: r) x y) false
      (out d (List.replicate p true)) := by
  induction p with
  | zero =>
    simp only [List.replicate_zero,show out d [] = [] by simp [out]]
    exact .done (plain (Nat.zero_le _) (by simp [base,putHeader]))
  | succ p ih =>
    have g := Run.atom (s := base (putHeader (p+1) r) x y) (w := w) (B := B)
      (r := fun i c =>
        {write := c,flag := i.getD false,take := i.getD false,
         emit := if d && i.getD false then some true else none})
      rfl (Nat.zero_le _)
    have h : Run w B (.atom fun i c =>
        {write := c,flag := i.getD false,take := i.getD false,
         emit := if d && i.getD false then some true else none})
        (base (putHeader (p+1) r) x y) (base (putHeader p r) x y) true (out d [true]) := by
      cases d <;> simpa [base,advance,putHeader,Transducer.move,out] using g
    have z := Run.more h ih
    cases d <;> simpa [headerLoop,out,List.replicate_succ] using z

theorem intro_run (d : Bool) (p : Nat) :
    Run w B (introPass d) (base (putHeader 1 (putHeader p r)) x y) (base r x y)
      true (out d (putHeader p [])) := by
  have k := thenRun (header_run (w := w) (B := B) (x := x) (y := y) (r := r) d p)
    (eat_run d false (r := r) (Nat.zero_le _) rfl)
  have e : List.replicate p true ++ [false] = putHeader p [] := by
    clear k
    induction p with
    | zero => rfl
    | succ p ih => simp [List.replicate_succ,putHeader,ih]
  have z : Run w B (seq (headerLoop d) (eat d)) (base (putHeader p r) x y)
      (base r x y) true (out d (putHeader p [])) := by
    cases d <;> simpa [out,base,e] using k
  exact thenRun (eat_run false true (s := base (putHeader 1 (putHeader p r)) x y)
    (r := false :: putHeader p r) (Nat.zero_le _) rfl)
    (thenRun (eat_run false false (r := putHeader p r) (Nat.zero_le _) rfl) z)

def field := seq seek (seq left (copyFrom true))

theorem field_run (i : Fin p) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    Run w B field (base (putIndex i r) x y) (base r x y) true (putIndex i []) := by
  obtain ⟨j,h⟩ : ∃ j, x.length = j+1 := ⟨x.length-1,by have := indexWidth_pos p; omega⟩
  have g := seek_run (w := w) (r := putIndex i r) (y := y) 0 (Nat.zero_le _) le
  rw [h] at g
  have a := copy_run (w := w) (B := B) (r := putIndex i [] ++ r) (x := x) (y := y)
    true j (by omega)
  have len : (putIndex i []).length = j + 1 := by simp [putIndex_length,← sz,h]
  rw [decide_eq_true (by rw [List.length_append,len]; omega),← len,List.take_left,
    List.drop_left,← putIndex_append,List.nil_append] at a
  exact thenRun g (thenRun (left_run j (by omega)) a)

end ATL.Complexity.Serial
