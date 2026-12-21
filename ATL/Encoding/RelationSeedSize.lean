import ATL.Encoding.RelationSeedClock

namespace ATL.Encoding.Listed.Relation.VM.Seed
open RelationCheck

variable {q r p : Nat} (X : Table q p) (Y : Table r p)

theorem initLength (i : Key q r) : ((init X Y i).bits Empty.elim).length = 28*p+3 := by
  have g (xs : List (Fin p)) :
      (LabelWriter.circuit (X.bit i.1) (Y.bit i.2) xs).length = 28*xs.length+3 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change ((LabelWriter.chunk _ _) ++ (LabelWriter.circuit _ _ xs ++ LabelWriter.andBits)).length = _
      rw [List.length_append,List.length_append,ih,
        show ∀ a b, (LabelWriter.chunk a b).length = 24 from fun _ _ => rfl,
        show LabelWriter.andBits.length = 4 from rfl,List.length_cons]
      omega
  have e := g (List.finRange p)
  rw [List.length_finRange] at e
  exact e

theorem size : (startBits X Y).length = q*r*(28*p+7)+4 := by
  have c (i : Key q r) :
      ((init X Y i).bits Empty.elim ++ emit).length = 28*p+7 := by
    rw [List.length_append,initLength,show emit.length = 4 from rfl]
  rw [startBits,stage,List.length_append,show barrier.length = 4 from rfl]
  simp only [emitAll,seed,List.length_flatMap,List.map_map,Function.comp_def,c,
    List.map_const',List.sum_replicate_nat,count]

theorem exactTime (q r p : Nat) :
    time q r p = q*r*(33*p+14) + q*(3*p+7) + p+9 := by
  simp only [time,rowTime,cellTime,resetTime,slide,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  simp only [Nat.mul_comm _ 30,Nat.mul_comm _ 33,Nat.mul_comm _ 14,Nat.mul_comm _ 3,
    Nat.mul_comm _ 7,Nat.mul_comm _ 9,Nat.mul_assoc]
  omega

theorem clock (a : 0 < q) (b : 0 < r) (c : 0 < p) :
    (startBits X Y).length ≤ time q r p ∧ time q r p ≤ 2*(startBits X Y).length := by
  rw [size,exactTime]
  have u := Nat.le_mul_of_pos_right q b
  have v := Nat.le_mul_of_pos_left p a
  have h := Nat.mul_le_mul_right p u
  have j := Nat.le_mul_of_pos_right (q*r) c
  simp only [Nat.mul_add,Nat.mul_left_comm (q*r) 28,Nat.mul_left_comm (q*r) 33,
    Nat.mul_left_comm q 3,Nat.mul_comm (q*r) 7,Nat.mul_comm (q*r) 14,Nat.mul_comm q 7]
  omega

theorem mono (B : Nat) (a : q ≤ B) (b : r ≤ B) (c : p ≤ B) :
    time q r p ≤ time B B B := by
  rw [exactTime,exactTime]
  have h := Nat.mul_le_mul (Nat.mul_le_mul a b) (show 33*p+14 ≤ 33*B+14 by omega)
  have g := Nat.mul_le_mul a (show 3*p+7 ≤ 3*B+7 by omega)
  omega

end ATL.Encoding.Listed.Relation.VM.Seed
