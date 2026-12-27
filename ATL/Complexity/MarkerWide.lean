import ATL.Complexity.MarkerJoin

/-! A direct fixed-width destination for the scanner. All marker leaves and guard macros are printed at their final mask width. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}
namespace Single
open FixedMask
variable (k : Nat)

def text (f : F 1) := putTree (widen k f) []
def andPart (f : F 1) := negBits ++ orBits ++ negBits ++ text k f ++ negBits
def control := orBits ++ negBits ++ text k real
def mask := (Vector.replicate k false).toList
def xTag : Word := [false,true,true] ++ mask k
def gTag : Word := [true,false,false] ++ mask k
def header := putHeader k (putHeader 1 (andPart k real ++ andPart k (ag stable)))
def unitStep := andPart k (.neg bit) ++ xTag k
def chainBits (i : Nat) := negBits ++ xTag k ++ negBits ++
  (List.finRange (i+1)).flatMap (fun _ => unitStep k) ++ text k (depth 0)

theorem appendText (f : F 1) (r : Word) : putTree (widen k f) r = text k f ++ r := by
  simp only [text,← putTree_append,List.nil_append]

theorem andText (f g : F 1) : text k (both f g) = andPart k f ++ text k g := by
  change negBits ++ (orBits ++ (negBits ++ putTree (widen k f) (negBits ++ text k g))) = _
  rw [appendText]; simp [andPart,List.append_assoc]

theorem xText (f : F 1) : text k (ax f) = xTag k ++ text k f := by
  simp [text,ax,xTag,mask,widen,putTree]

theorem gText (f : F 1) : text k (ag f) = gTag k ++ text k f := by
  simp [text,ag,gTag,mask,widen,putTree]

theorem guardText (f : F 1) : text k (guardReal f) = control k ++ text k f := by
  change orBits ++ (negBits ++ putTree (widen k real) (text k f)) = _
  rw [appendText]; simp [control,List.append_assoc]

theorem repeated (i : Nat) :
    text k (depth i) = (List.finRange i).flatMap (fun _ => unitStep k) ++ text k (depth 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show depth (i+1) = both (.neg bit) (ax (depth i)) from rfl,andText,xText,ih]
    simp only [List.finRange_succ,List.flatMap_cons,List.flatMap_map,unitStep,List.append_assoc]

theorem headText (f : F p) : SerialMaps.wide k (reduce f) = header k ++ text k (map f) := by
  change putHeader k (putHeader 1 (text k (reduce f))) = _
  rw [reduce,andText,andText,header,← putHeader_append,← putHeader_append,List.append_assoc]

end Single

end ATL.Complexity.Marker
