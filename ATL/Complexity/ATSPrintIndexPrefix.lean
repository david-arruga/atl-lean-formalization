import ATL.Complexity.ATSPrintIndexFields

/-! Replace a list header by an explicit label prefix. This is the
difference between a counted list and the row's fixed-size directory
of agents. The empty prefix gives an ordinary headerless directory. -/
namespace ATL.Complexity.ATSPrintIndex.Prefix
open Encoding ATSStack Frame

inductive Control (C : Type) where
  | start | bit | call (q : C) | strip | restore | tag | done (b : Bool)

variable {C A : Type} [DecidableEq A]

instance [Listing C] : Listing (Control C) where
  data := [.start,.bit,.strip,.restore,.tag,.done true,.done false] ++
    (Listing.data (A := C)).map Control.call
  mem q := by
    cases q with
    | done b => cases b <;> simp
    | call c => exact List.mem_append_right _ (List.mem_map.mpr ⟨c,Listing.mem _,rfl⟩)
    | _ => simp

abbrev Track (A : Type) := A ⊕ Unit

def pair {X : Type} (inner : A → X) (v : X) : Track A → X
  | .inl a => inner a
  | .inr _ => v

def layer (R : Ports A) : Ports (Track A) :=
  ⟨.inl R.src,.inl R.dst,by simpa using R.ne⟩

private def action (m : Control C) (body : Edits A Bool := fun _ => .stay)
    (extra : Op Bool := .stay) : Control C × Edits (Track A) Bool := (m,pair body extra)

def both (R : Ports A) (a b : Op Bool) : Edits A Bool := fun i =>
  if i = R.src then a else changeAt R.dst b i

variable (P : Program C A Bool) (R : Ports A)

def instruction (m : Control C) (col : Column (Track A) Bool) :
    Control C × Edits (Track A) Bool :=
  match m with
  | .start =>
    match col (.inl R.src) with
    | some b => action (if b then .bit else .call P.start) (changeAt R.src .pop)
    | none => action (.done false)
  | .bit =>
    match col (.inl R.src) with
    | some b => action .start (changeAt R.src .pop) (.push b)
    | none => action (.done false)
  | .call q =>
    match P.answer q with
    | none =>
      let a := P.instruction q (fun k => col (.inl k))
      action (.call a.1) a.2
    | some true => action .strip
    | some false => action (.done false)
  | .strip =>
    match col (.inl R.dst) with
    | some true => action .strip (changeAt R.dst .pop)
    | some false => action .restore (both R (.push false) .pop)
    | none => action (.done false)
  | .restore =>
    match col (.inr ()) with
    | some b => action .tag (both R (.push b) (.push b)) .pop
    | none => action (.done true)
  | .tag => action .restore (changeAt R.src (.push true))
  | .done b => action (.done b)

def adapt : Program (Control C) (Track A) Bool where
  start := .start
  answer := fun | .done b => some b | _ => none
  instruction := instruction P R
  input := fun _ => none

def labels : Word → Word
  | [] => []
  | b :: w => true :: b :: labels w

def input (l w : Word) := labels l ++ (false :: w)

theorem input_length (l w : Word) : (input l w).length = 2*l.length+1+w.length := by
  induction l with
  | nil => simp [input,labels,Nat.add_comm]
  | cons b l ih =>
    have e : input (b :: l) w = true :: b :: input l w := rfl
    simp only [e,List.length_cons,ih]
    omega

end ATL.Complexity.ATSPrintIndex.Prefix
