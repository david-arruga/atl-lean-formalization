import ATL.Encoding.ListedRequestTrace

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

/-- Count one radix fetch per recursion level. The tail is built once. -/
def generate : {k : Nat} → (d : Menus k) → (List (Joint d) × Nat) × Nat
  | 0, _ => (([fun a => Fin.elim0 a],1),0)
  | _+1, d =>
    let t := generate (tailMenus d)
    let choices := List.finRange (d 0).val
    let js := choices.flatMap fun i => t.1.1.map (joinMove (d := d) i)
    ((js,t.1.2+js.length),t.2+1)

theorem generate_eq {k : Nat} (d : Menus k) :
    generate d = (ProfileCost.build (fun a => (d a).val)
      (fun a => List.finRange (d a).val),k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [generate,ih,ProfileCost.build]
    rfl

def headers {k : Nat} (d : Menus k) (xs : List (Fin k)) :=
  xs.foldr (fun a (t : Word × Nat) =>
    (Block.positive.bits (d a) ++ t.1,t.2+1)) ([],0)

theorem headers_eq {k : Nat} (d : Menus k) :
    headers d (List.finRange k) = ((Block.positive.seq k).bits d,k) := by
  have aux (xs : List (Fin k)) :
      headers d xs = (xs.flatMap fun i => Block.positive.bits (d i),xs.length) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      unfold headers at *
      rw [List.foldr_cons,ih]
      rfl
  rw [aux,Block.seq_bits,List.length_finRange]

def widthReads {k : Nat} (d : Menus k) :=
  (generate d).2 + (headers d (List.finRange k)).2

theorem twice {k : Nat} (d : Menus k) : widthReads d = 2*k := by
  rw [widthReads,generate_eq,headers_eq,Nat.two_mul]

end ATL.Encoding.Listed.Wire.Pull.Schedule
