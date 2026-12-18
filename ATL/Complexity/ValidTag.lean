import ATL.Complexity.ValidInsert

/-! Three passes insert the negation code in reverse order. Each pass
leaves the two unary headers untouched and starts again at zero. -/
namespace ATL.Complexity.ValidTag
open Encoding DecisionLink DecisionSeq ValidHeader InputCursor
variable {a : Nat}

def field (r p : Nat) (w : Word) := putHeader r (putHeader p w)
def locate (a : Nat) := follow (skipOne a) (skipOne a)
def put (a : Nat) (b : Bool) := follow (locate a) (ValidInsert.insert a b)
def machine (a : Nat) := follow (put a true) (follow (put a false) (put a false))

theorem located (a r p : Nat) (w : Word) :
    Call (locate a) 0 (Machine.initialTape (field r p w)) (r+1+(p+1))
      true ↑(r+1+(p+1) : Nat) (Machine.initialTape (field r p w)) := by
  have h := start a (field r p w)
  unfold field at h
  have t := ValidHeader.skip r h
  rw [← List.nil_append (putHeader p w),putHeader_append] at h
  have q := InputCursor.skip (putHeader r []) h
  rw [← putHeader_append,List.nil_append] at q
  simp only [putHeader_length,List.length_nil,Nat.add_zero,Int.zero_add] at q t
  rw [Int.natCast_add (r+1) (p+1)]
  exact pass t (ValidHeader.skip p q)

theorem one (a r p : Nat) (w : Word) (b : Bool) :
    Call (put a b) 0 (Machine.initialTape (field r p w)) (2*(field r p w).length+3)
      true 0 (Machine.initialTape (field r p (b :: w))) := by
  have q := ValidInsert.run a b (field r p []) w
  have cat (v : Word) : field r p [] ++ v = field r p v := by
    rw [field,← putHeader_append,← putHeader_append,List.nil_append]; rfl
  rw [cat,cat,show (field r p []).length = r+1+(p+1) by simp [field,putHeader_length]] at q
  have t := pass (located a r p w) q
  refine cast (congrArg (fun d => Call (put a b) 0 (Machine.initialTape (field r p w)) d true 0
    (Machine.initialTape (field r p (b :: w)))) ?_) t
  simp only [field,putHeader_length,List.length_cons]
  omega

theorem run (a r p : Nat) (w : Word) :
    Call (machine a) 0 (Machine.initialTape (field r p w)) (6*(field r p w).length+15)
      true 0 (Machine.initialTape (field r p (HardDeadline.negBits ++ w))) := by
  have t := pass (one a r p w true) (pass (one a r p (true :: w) false)
    (one a r p (false :: true :: w) false))
  refine cast (congrArg (fun d => Call (machine a) 0 (Machine.initialTape (field r p w)) d true 0
    (Machine.initialTape (field r p (HardDeadline.negBits ++ w)))) ?_) t
  simp only [field,putHeader_length,List.length_cons]
  omega

theorem absent (a r : Nat) (w : Word) (bad : readHeader w = none) :
    Call (machine a) 0 (Machine.initialTape (putHeader r w)) ((putHeader r w).length+1)
      false (putHeader r w).length (Machine.initialTape (putHeader r w)) := by
  have h := start a (putHeader r w)
  have t := ValidHeader.skip r h
  rw [← List.nil_append w,putHeader_append] at h
  have q := InputCursor.skip (putHeader r []) h
  rw [← putHeader_append,List.nil_append] at q
  simp only [putHeader_length,List.length_nil,Nat.add_zero,Int.zero_add] at q t
  rw [putHeader_length,Nat.add_assoc (r+1) w.length 1,Int.natCast_add (r+1) w.length]
  exact fail _ (fail _ (pass t (missing q bad)))

end ATL.Complexity.ValidTag
