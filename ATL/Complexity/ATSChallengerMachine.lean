import ATL.Complexity.ATSChallenger
import ATL.Complexity.ATSPrintVisitPath

/-! Write from right to left. The two unary inputs have zero guards.
The outer driver can issue all the challenger actions in reverse order,
so no final reversal of the result is needed. The distinguished block
is a fixed part of the finite program. -/
namespace ATL.Complexity.ATSFlagScan.Burst
open Encoding ATSStack ATSPrintIndex

inductive Track
  | count | index | saved | temp | out
  deriving DecidableEq

instance : Listing Track where
  data := [.count,.index,.saved,.temp,.out]
  mem i := by cases i <;> simp

inductive Part
  | later | center | earlier
  deriving DecidableEq

instance : Listing Part where
  data := [.later,.center,.earlier]
  mem i := by cases i <;> simp

inductive Q
  | start | skip | post | fill | pre | zero | tag | done
  | menu | copy | restore | loop | action
  | burst (p : Part) (i : Fin 16)
  deriving DecidableEq

instance : Listing Q where
  data := [.start,.skip,.post,.fill,.pre,.zero,.tag,.done,
    .menu,.copy,.restore,.loop,.action] ++
    (Listing.data (A := Part × Fin 16)).map (fun p => .burst p.1 p.2)
  mem q := by
    cases q with
    | burst p i => exact List.mem_append_right _ (List.mem_map.mpr ⟨(p,i),Listing.mem _,rfl⟩)
    | _ => simp

def act (q : Q) (c i s t r : Op Bool) : Q × Edits Track Bool :=
  (q,fun | .count => c | .index => i | .saved => s | .temp => t | .out => r)

def push (q : Q) (b : Bool) := act q .stay .stay .stay .stay (.push b)
def next : Part → Q
  | .later => .post
  | .center => .fill
  | .earlier => .pre

def segment (mid : Word) (p : Part) := if p == .center then mid else block false

def machine (mid : Word) (many : Bool) : Program Q Track Bool where
  start := if many then .menu else .start
  input _ := none
  answer q := if q == .done then some true else none
  instruction q x := match q with
    | .menu => push .copy false
    | .copy =>
      if x .count == some true then act .copy .pop (.push true) .stay (.push true) .stay
      else act .restore .stay .stay .stay .stay .stay
    | .restore =>
      if (x .temp).isSome then act .restore (.push true) .stay .stay .pop .stay
      else act .loop .stay .stay .stay .stay .stay
    | .loop =>
      if x .index == some true then act .start .stay .pop .stay .stay .stay
      else act .done .stay .stay .stay .stay .stay
    | .start => push .skip false
    | .skip =>
      if x .index == some true then act .skip .pop .pop (.push true) .stay .stay
      else act .post .pop .stay .stay .stay .stay
    | .post =>
      if x .count == some true then act (.burst .later 15) .pop .stay .stay (.push true) .stay
      else act (.burst .center 15) (.push true) .stay .stay .stay .stay
    | .fill =>
      if (x .temp).isSome then act .fill (.push true) .stay .stay .pop .stay
      else act .pre .stay .stay .stay .stay .stay
    | .pre =>
      if (x .saved).isSome then
        act (.burst .earlier 15) (.push true) (.push true) .pop .stay .stay
      else act .zero .stay .stay .stay .stay .stay
    | .zero => push .tag false
    | .tag => push (if many then .action else .done) true
    | .action => push .loop true
    | .burst p i =>
      push (if h : i.val = 0 then next p else .burst p ⟨i.val-1,by omega⟩)
        ((segment mid p)[i.val]?.getD false)
    | .done => act .done .stay .stay .stay .stay .stay

def guarded (n : Nat) (w : Word) := unary n ++ false :: w

def pos (u v : Word) (q : Q) (n i s t : Nat) (r : Word) : State Q Track Bool :=
  ⟨q,fun | .count => guarded n u | .index => guarded i v
         | .saved => unary s | .temp => unary t | .out => r⟩

end ATL.Complexity.ATSFlagScan.Burst
