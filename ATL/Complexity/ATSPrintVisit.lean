import ATL.Complexity.ATSPrintIndexVisits

/-! One action expressed as an ordered sequence of candidate flags.
The ordinal stack holds sixteen marks per earlier candidate. Reading
a positive flag transfers those marks through a temporary stack,
copying each one into the output before restoring the ordinal.
Both branches then advance the ordinal. -/
namespace ATL.Complexity.ATSPrintVisit
open Encoding ATSStack ATSPrintIndex

inductive Track
  | src | out | ordinal | temp
  deriving DecidableEq

instance : Listing Track where
  data := [.src,.out,.ordinal,.temp]
  mem i := by cases i <;> simp

inductive Target
  | ordinal | address | action
  deriving DecidableEq

instance : Listing Target where
  data := [.ordinal,.address,.action]
  mem i := by cases i <;> simp

inductive Control
  | tag | flag | send | back | wipe | done
  | burst (target : Target) (remaining : Fin 16)
  deriving DecidableEq

instance : Listing Control where
  data := [.tag,.flag,.send,.back,.wipe,.done] ++
    (Listing.data (A := Target × Fin 16)).map (fun p => .burst p.1 p.2)
  mem i := by
    cases i with
    | burst t j => exact List.mem_append_right _ (List.mem_map.mpr ⟨(t,j),Listing.mem _,rfl⟩)
    | _ => simp

def stacks (s r : Word) : Stacks Track Bool
  | .src => s
  | .out => r
  | _ => []

def input (xs : Word) := Prefix.input xs []
def output (xs : Word) := Flat.visit id xs 0 ++ Flat.lastAction

def act (q : Control) (s r i j : Op Bool) : Control × Edits Track Bool :=
  (q,fun | .src => s | .out => r | .ordinal => i | .temp => j)

def advance := Control.burst .ordinal 15

def next : Target → Control
  | .ordinal => .tag
  | .address => advance
  | .action => .done

def pulse (t : Target) (n : Fin 16) :=
  let q := if h : n.val = 0 then next t else Control.burst t ⟨n.val-1,by omega⟩
  match t with
  | .ordinal => act q .stay .stay (.push true) .stay
  | _ => act q .stay (.push true) .stay .stay

def program : Program Control Track Bool where
  start := .tag
  input _ := none
  answer q := match q with
    | .done => some true
    | _ => none
  instruction q x := match q with
    | .tag => act (if x .src == some true then .flag else .wipe) .pop .stay .stay .stay
    | .flag => act (if x .src == some true then .send else advance) .pop .stay .stay .stay
    | .send =>
      if (x .ordinal).isSome then act .send .stay (.push true) .pop (.push true)
      else act .back .stay (.push false) .stay .stay
    | .back =>
      if (x .temp).isSome then act .back .stay .stay (.push true) .pop
      else act (.burst .address 6) .stay .stay .stay .stay
    | .wipe =>
      if (x .ordinal).isSome then act .wipe .stay .stay .pop .stay
      else act (.burst .action 2) .stay (.push false) .stay .stay
    | .burst t n => pulse t n
    | .done => act .done .stay .stay .stay .stay

end ATL.Complexity.ATSPrintVisit
