import ATL.Complexity.PairAdvance

/-! A Boolean accumulator, a phase and one active control.
The number of states is independent of the number of visits. -/
namespace ATL.Complexity.FoldState
open DecisionLink

variable {n m a : Nat}
abbrev Phase (n m : Nat) := Sum (Fin n) (Fin m)
abbrev Q (n m : Nat) := Fin ((n+m)+(n+m))

def tag : Phase n m → Fin (n+m)
  | .inl p => ⟨p.val,by omega⟩
  | .inr p => ⟨n+p.val,by omega⟩

def untag (p : Fin (n+m)) : Phase n m :=
  if h : p.val < n then .inl ⟨p.val,h⟩ else .inr ⟨p.val-n,by omega⟩

theorem inverse (p : Phase n m) : untag (tag p) = p := by
  cases p with
  | inl i => simp [tag,untag]
  | inr i => simp [tag,untag,show ¬ n+i.val < n by omega]

def encode (z : Bool) (p : Phase n m) : Q n m :=
  tag (if z then .inl (tag p) else .inr (tag p))

def decode (p : Q n m) : Bool × Phase n m :=
  match untag p with
  | .inl q => (true,untag q)
  | .inr q => (false,untag q)

theorem unpack (b : Bool) (p : Phase n m) : decode (encode b p) = (b,p) := by
  cases b <;> simp [encode,decode,inverse]

variable (M : Machine n a) (N : Machine m a) (op : Bool → Bool → Bool) (z : Bool)

def machine : Machine ((n+m)+(n+m)) a where
  start := encode z (.inl M.start)
  answer p :=
    match decode p with
    | (acc,.inr q) => if N.answer q = some false then some acc else none
    | _ => none
  transition p x :=
    match decode p with
    | (acc,.inl q) =>
      match M.answer q with
      | some b => ⟨encode (op acc b) (.inr N.start),x,.stay⟩
      | none => retarget (fun r => encode acc (.inl r)) (M.transition q x)
    | (acc,.inr q) =>
      if N.answer q = some true then ⟨encode acc (.inl M.start),x,.stay⟩
      else retarget (fun r => encode acc (.inr r)) (N.transition q x)

theorem body (b : Bool) : Embeds M (machine M N op z) (fun p => encode b (.inl p)) := by
  intro x live
  simp [Machine.tick,machine,rename,unpack,live,retarget]

theorem counter (b : Bool) : Embeds N (machine M N op z) (fun p => encode b (.inr p)) := by
  intro x live
  simp [Machine.tick,machine,rename,unpack,live,retarget]

end ATL.Complexity.FoldState
