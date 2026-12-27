import ATL.Complexity.ATSSequential

/-! Decode a verifier input to replay a supplied answer prefix.
The first absent position determines the round. The certificate is
the remaining suffix after two full masks. Only the behaviour on
canonical inputs is needed for the replay equivalence. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding

structure History (s : Nat) where
  word : Word
  answers : Fin ((word.length+2)^s) → Bool
  index : Fin ((word.length+2)^s)
  cert : Word

private def suffix (s : Nat) (w u : Word) : Option (History s) := do
  let p := (w.length+2)^s
  let (mask,t) ← readMask p u
  let (a,z) ← readMask p t
  let i := mask.toList.findIdx Bool.not
  if h : i < p then some ⟨w,fun j => a[j.val],⟨i,h⟩,z⟩ else none

def decode (s : Nat) (u : Word) : Option (History s) := do
  let (n,v) ← readHeader u
  suffix s (v.take n) (v.drop n)

theorem first_absent {p : Nat} (r : Fin p) :
    (List.ofFn (ATSSequential.present r)).findIdx Bool.not = r.val := by
  apply (List.findIdx_eq (by simp : r.val < (List.ofFn (ATSSequential.present r)).length)).mpr
  constructor
  · simp [ATSSequential.present]
  · intro j h
    simp [ATSSequential.present,h]

theorem mask_ofFn {p : Nat} (f : Fin p → Bool) (z : Word) :
    readMask p (List.ofFn f ++ z) = some (Vector.ofFn f,z) := by
  simpa only [Vector.toList_ofFn] using readMask_append (Vector.ofFn f) z

theorem decode_input (s : Nat) (w : Word) (a : Fin ((w.length+2)^s) → Bool)
    (r : Fin ((w.length+2)^s)) (z : Word) :
    decode s (ATSSequential.input w a r z) =
      some ⟨w,ATSSequential.earlier a r,r,z⟩ := by
  simp only [decode,ATSSequential.input,ATSVerifier.prefix_pair,readHeader_putHeader,
    bind,Option.bind_some,List.take_left,List.drop_left,List.append_assoc]
  simp only [suffix,bind,Option.bind_some,mask_ofFn,
    Vector.toList_ofFn,first_absent,dif_pos r.isLt,Vector.getElem_ofFn,Fin.eta]

end ATL.Complexity.ATSOracleTape
