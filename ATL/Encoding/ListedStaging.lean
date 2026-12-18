import ATL.Encoding.ListedLocalWork

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost

variable {α : Type} {d : Nat} {f : Word → Job α} {g : Word → Trace α}

def overhead (scan : Bool) : Nat := if scan then 3 else 2

/-- The head is retained while the tail runs. Only a successful tail
builds the cons cell. A later length check visits that cell once. -/
def charge (scan : Bool) (x : Job α) (y : Job (List α)) : Job (List α) :=
  if x.trace.out.1.isSome then
    let m := if y.trace.out.1.isSome then 1 else 0
    { y with work := add y.work { staged := 1, conses := m, lengths := if scan then m else 0 } }
  else y

def collect (scan : Bool) (j : Word → Job α) : Nat → Word → Job (List α)
  | 0, u => free (pureT [] u)
  | n+1, u =>
    let x := j u
    let y := bindJ x fun a v => bindJ (collect scan j n v) fun xs r => free (pureT (a :: xs) r)
    charge scan x y

theorem extra (scan ok : Bool) :
    Work.total { staged := 1, conses := if ok then 1 else 0, lengths := if scan then (if ok then 1 else 0) else 0 } ≤ overhead scan := by
  cases scan <;> cases ok <;> decide

theorem collect_ok (scan : Bool) (h : ∀ u, Fits d (f u) (g u))
    (pos : ∀ u a r, (g u).out.1 = some (a,r) → 0 < (g u).bits)
    (n : Nat) (u : Word) :
    Fits (d + overhead scan) (collect scan f n u) (many g n u) := by
  induction n generalizing u with
  | zero => exact free_ok _
  | succ n ih =>
    rw [collect,many]
    have e := (h u).erase
    have bd := (h u).budget
    cases hx : (g u).out.1 with
    | none =>
      constructor
      · simp [charge,bindJ,e,hx,seqT]
      · simp only [charge,bindJ,e,hx,seqT,Option.isSome_none,Bool.false_eq_true,if_false]
        exact Nat.le_trans bd (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    | some v =>
      obtain ⟨a,r⟩ := v
      have tail := bind_ok (ih r) (g := fun xs => pureT (a :: xs))
        (f := fun xs z => free (pureT (a :: xs) z)) (fun _ _ => free_ok _)
      have hd := pos u a r hx
      constructor
      · simp only [charge,e,hx,bindJ,seqT,Option.isSome_some,if_true]
        simp only [bindJ,seqT] at tail
        rw [tail.erase]
      · have hb := tail.budget
        simp only [charge,e,hx,Option.isSome_some,if_true,bindJ,seqT,add_total,Nat.mul_add]
        simp only [bindJ,seqT] at hb
        rw [Nat.add_mul]
        have lo := Nat.mul_le_mul_left (overhead scan) hd
        simp only [Nat.mul_one] at lo
        apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add bd hb) (extra scan _))
        omega

theorem consumes {c : Field α} {k : Nat} (h : ∀ u, Sound k u (c.run u) (g u))
    (pos : ∀ a, 0 < (c.bits a).length) (u : Word) (a : α) (r : Word)
    (e : (g u).out.1 = some (a,r)) : 0 < (g u).bits := by
  rw [(h u).erase] at e
  have b := (h u).exactBits a r e
  have bb := congrArg List.length ((c.exactRead ..).mp e)
  rw [List.length_append] at bb
  have := pos a
  omega

end ATL.Encoding.Listed.Wire.Pull.Local
