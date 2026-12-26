import ATL.Complexity.ATSClauseCompose

/-! MC-011. Extra indexed charges when size parameters are
recomputed rather than reused. The direct binary reader can
rescan its dictionary for the range check at *each* literal.
Names remain references to bit lists. Their bit comparisons
are already charged individually by Binary.seek. -/
namespace ATL.Complexity.ATSRecount
open Encoding ATSClauses ATSOnWords

/-- A list length pass inspects each node, advances and increments.
Two further units cover the empty test and initial value. -/
def lengthFee {α : Type} : List α → Nat
  | [] => 2
  | _ :: xs => lengthFee xs + 3

theorem length_eq {α : Type} (xs : List α) : lengthFee xs = 3*xs.length+2 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [lengthFee,ih,List.length_cons]; omega

/-- Three independent dictionary length passes per clause.
Add a unit per literal to pass the length to the comparison. -/
def lookups (db : List Word) : Binary.Form → Nat
  | [] => 0
  | _ :: f => 3*(lengthFee db+1) + lookups db f

theorem lookups_eq (db : List Word) (f : Binary.Form) :
    lookups db f = 3*f.length * (3*db.length+3) := by
  induction f with
  | nil => simp [lookups]
  | cons _ f ih =>
    rw [lookups,length_eq,ih,List.length_cons,Nat.mul_succ 3 f.length,Nat.add_mul]
    omega

/-- In addition to the dictionary stored by pack, allow a fresh
pass to reconstruct the name list at the writer boundary, count
its three entries per clause and recompute the clause count. -/
def dictionary (f : Binary.Form) :=
  lookups (Binary.names f) f + 32*(f.length+1)

theorem dictionary_bound {w : Word} {f : Binary.Form} (h : (Binary.parse w).out = some f) :
    dictionary f ≤ 9*(w.length+4)^2 := by
  have d := (Binary.dimensions h).1
  have m := Nat.mul_le_mul (show 3*f.length ≤ 3*w.length by omega)
    (show 3*(Binary.names f).length+3 ≤ 3*w.length by omega)
  rw [show 3*w.length*(3*w.length) = 9*(w.length*w.length) by
    change 3*w.length*(3*w.length) = (3*3)*(w.length*w.length)
    ac_rfl] at m
  rw [dictionary,lookups_eq,Nat.pow_two,Nat.add_mul,Nat.mul_add w.length]
  omega

/-- Only the branch using the dictionary incurs these charges.
Both the parsed input and the materialized array are shared. -/
def translate (w : Word) : Emit.Tape :=
  let d := Binary.parse w
  Emit.extra (d.cost+5) (match d.out with
    | none => Emit.write Binary.noCase
    | some [] => Emit.write Binary.yesCase
    | some (c :: f) =>
      let v := Binary.pack (c :: f) (Nat.succ_pos _)
      Emit.extra (v.cost + dictionary (c :: f)) (Emit.write v.out))

theorem translate_out (w : Word) : (translate w).out = (Binary.translate w).out := by
  unfold translate Binary.translate
  dsimp only [Emit.extra]
  cases (Binary.parse w).out with
  | none => rfl
  | some f => cases f <;> rfl

theorem translate_cost (w : Word) :
    (translate w).cost = (Binary.translate w).cost +
      match (Binary.parse w).out with
      | some (c :: f) => dictionary (c :: f)
      | _ => 0 := by
  unfold translate Binary.translate
  dsimp only [Emit.extra]
  cases (Binary.parse w).out with
  | none => simp only [Nat.add_zero]
  | some f => cases f <;> dsimp only <;> omega

end ATL.Complexity.ATSRecount
