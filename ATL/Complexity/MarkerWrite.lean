import ATL.Complexity.MarkerScan

/-! Prefix fragments for the one-letter tree. The countdown prefix repeats once per unit of the decoded index plus one. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

def bits (f : F 1) := putTree f.toInput []
def negBits : Word := [false,false,true]
def orBits : Word := [false,true,false]
def axBits : Word := [false,true,true,false]
def agBits : Word := [true,false,false,false]
def andHead (f : F 1) := negBits ++ orBits ++ negBits ++ bits f ++ negBits
def guardHead := orBits ++ negBits ++ bits real
def lead := putHeader 1 (putHeader 1 (andHead real ++ andHead (ag stable)))
def tick := andHead (.neg bit) ++ axBits
def leaf (i : Nat) := negBits ++ axBits ++ negBits ++
  (List.finRange (i+1)).flatMap (fun _ => tick) ++ bits (depth 0)

theorem glue (f : F 1) (r : Word) : putTree f.toInput r = bits f ++ r := by
  simp only [bits,← putTree_append,List.nil_append]

theorem both_bits (f g : F 1) : bits (both f g) = andHead f ++ bits g := by
  change negBits ++ (orBits ++ (negBits ++ putTree f.toInput (negBits ++ bits g))) = _
  rw [glue]
  simp [andHead,List.append_assoc]

theorem repeatTick (i : Nat) :
    bits (depth i) = (List.finRange i).flatMap (fun _ => tick) ++ bits (depth 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show depth (i+1) = both (.neg bit) (ax (depth i)) from rfl,both_bits,show bits (ax (depth i)) = axBits ++ bits (depth i) from rfl,ih]
    simp only [List.finRange_succ,List.flatMap_cons,List.flatMap_map,tick,List.append_assoc]

theorem prefixBits (f : F p) : out f = lead ++ bits (map f) := by
  change putHeader 1 (putHeader 1 (bits (reduce f))) = _
  rw [reduce,both_bits,both_bits,lead,← putHeader_append,← putHeader_append,List.append_assoc]

end ATL.Complexity.Marker
